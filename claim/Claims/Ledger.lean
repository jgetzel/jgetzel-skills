import Claims.Text
import Claims.Host
import Claims.Types

/-! Sized claims on a machine's cores and memory. The ledger is a directory of files per machine and user, kept by one
`sh` script (`SCRIPT`) that runs here or through `hc exec`; this file holds the script, how it is run, and its answers. -/

namespace Claims

/-- Busy cores from two reads of /proc/stat's first line (Linux): `ncpu * Δnon-idle / Δtotal`; idle is idle + iowait,
total the first eight fields (guest is already in user). -/
def BUSY_AWK : String :=
  "{t=0; for(i=2;i<=8;i++)t+=$i; idle=$5+$6; if(NR==1){t1=t;i1=idle}else{dt=t-t1; printf(\"%.2f\", (dt>0 ? n*(dt-(idle-i1))/dt : 0))}}"

/-- Available KiB from macOS `vm_stat`: free + inactive + speculative + purgeable pages (as `Machine.darwinMem`). -/
def DARWIN_MEM_AWK : String :=
  "/page size of/{for(i=1;i<=NF;i++)if($i~/^[0-9]+$/)ps=$i} " ++
  "/^Pages (free|inactive|speculative|purgeable):/{gsub(/\\./,\"\",$NF); n+=$NF} END{print int(n*ps/1024)}"

/-- The admission decision `Admit.decide` in awk; run as `LC_ALL=C awk -v … ADMIT_AWK`.
Variables: now ncpu total busy avail capc capm resc resm limc limm off id first since cores mem est (`busy` decimal,
`cores` a number or `all`, `est` a number or `-`, `resc resm` the file's values unclamped, `first` the requester's ticket's
first or `now`, `since` its `@since` or empty). Input: `c <claim line>` per live claim, `q <id> <ticket line>` per live
ticket (the requester's own is skipped). Output, one line: `off` | `never <capc> <capm>` | `ok <cores> <mem_kb>` |
`wait <max(0,fc)> <max(0,fm)> <ahead> <since|->` (`Admit.awkLine`; `try` prints the first four words). Ids compare as strings. -/
def ADMIT_AWK : String :=
"function mx(a, b) { return a > b ? a : b }
function mn(a, b) { return a < b ? a : b }
function before(f1, i1, f2, i2) { return f1 < f2 || (f1 == f2 && (i1 \"\") < (i2 \"\")) }
function endof(i) { return mx(now + 0, cs[i] + ce[i]) }
function held(j) {
  if (hs[j] && ts[j] + " ++ toString Admit.YIELD ++ " <= now + 0) return 1
  return tx[j] ? (!whole || resc + 0 != 0 || resm + 0 != 0) : (tc[j] > limc + 0 || tm[j] > fm + sm)
}
function fits(j, tau,  i, rc, rm) {
  if (tx[j]) { for (i = 1; i <= nc; i++) if (!he[i] || endof(i) > tau) return 0; return 1 }
  for (i = 1; i <= nc; i++) if (he[i] && endof(i) <= tau) { rc += cc_[i]; rm += cm_[i] }
  return tc[j] <= limc - sc + rc && tm[j] <= fm + rm
}
$1 == \"c\" { nc++; cc_[nc] = $2 + 0; cm_[nc] = $3 + 0; cs[nc] = $5 + 0
  if ($6 ~ /^~[0-9]+$/) { he[nc] = 1; ce[nc] = substr($6, 2) + 0 } else he[nc] = 0 }
$1 == \"q\" && ($2 \"\") != (id \"\") { nt++; tid[nt] = $2; tf[nt] = $3 + 0; tx[nt] = ($4 == \"all\"); tc[nt] = $4 + 0; tm[nt] = $5 + 0
  if ($6 ~ /^@[0-9]+$/) { hs[nt] = 1; ts[nt] = substr($6, 2) + 0 } else hs[nt] = 0 }
END {
  if (off + 0) { print \"off\"; exit }
  whole = (capc + 0 >= ncpu + 0 && capm + 0 >= total + 0)
  excl = (cores == \"all\")
  if (excl ? !whole : (cores + 0 > capc + 0 || mem + 0 > capm + 0)) { printf \"never %.0f %.0f\\n\", capc, capm; exit }
  for (i = 1; i <= nc; i++) { sc += cc_[i]; sm += cm_[i] }
  k = int(ncpu / 8); if (k < 1) k = 1
  out = int(busy - sc + 0.5) - k; if (out < 0) out = 0
  fc = mn(limc - sc, ncpu - sc - out); fm = mn(limm - sm, avail)
  quiet = (resc + 0 == 0 && resm + 0 == 0 && out == 0)
  ahead = 0; h = 0
  for (j = 1; j <= nt; j++)
    if (!held(j) && before(tf[j], tid[j], first + 0, id)) {
      ahead++
      if (!h || before(tf[j], tid[j], tf[h], tid[h])) h = j
    }
  bf = 0
  if (h && est != \"-\") {
    best = \"\"
    for (e = 0; e <= nc; e++) {
      if (e > 0 && !he[e]) continue
      tau = e ? endof(e) : now + 0
      if ((best == \"\" || tau < best) && fits(h, tau)) best = tau
    }
    bf = (best != \"\" && now + est <= best)
  }
  if (excl ? (nc == 0 && quiet) : (cores + 0 <= fc && mem + 0 <= fm)) fit = 1; else fit = 0
  if (fit && (ahead == 0 || bf)) { if (excl) printf \"ok %.0f %.0f\\n\", ncpu, avail; else printf \"ok %.0f %.0f\\n\", cores, mem; exit }
  # blocked only by unclaimed use (Admit.blockedOut): the clock of the yield
  bo = (nc == 0 && !fit && (excl ? (resc + 0 == 0 && resm + 0 == 0) : (cores + 0 <= limc + 0 && mem + 0 <= fm)))
  printf \"wait %.0f %.0f %d %s\\n\", mx(0, fc), mx(0, fm), ahead, (bo ? (since != \"\" ? sprintf(\"%.0f\", since) : sprintf(\"%.0f\", now)) : \"-\")
}"

/-- The command `cmd` as `sh -c` runs it, at the lowest CPU priority and, where `ionice` works, idle I/O. The exit code is
the command's. -/
def lowPrioWith (tail : String) : String :=
  s!"if ionice -c3 true 2>/dev/null; then exec ionice -c3 nice -n 19 {tail}; else exec nice -n 19 {tail}; fi"

/-- `sh -c (lowPrio cmd)` runs the shell command `cmd` at the lowest priority. -/
def lowPrio (cmd : String) : String := lowPrioWith ("sh -c " ++ shquote cmd)

/-- `sh -c (memCap unit memKb cmd)` runs the shell command `cmd` in its own systemd user scope `unit` with
`MemoryMax=memKb` KiB and no swap, where the machine has one; elsewhere it warns on stderr and runs `cmd` uncapped. -/
def memCap (unit : String) (memKb : Int) (cmd : String) : String :=
  s!"if systemd-run --user --scope --quiet true 2>/dev/null; then exec systemd-run --user --scope --quiet --collect --unit={unit} -p MemoryMax={memKb}K -p MemorySwapMax=0 -- sh -c {shquote cmd}; " ++
  s!"else echo 'claim: memory not capped here (no systemd user scope); --mem is a reservation only' >&2; exec sh -c {shquote cmd}; fi"

/-- The same for an argv: `sh -c LOWPRIO_ARGV sh cmd args…`. -/
def LOWPRIO_ARGV : String := lowPrioWith "\"$@\""

/-- The script's first half: the ledger's place, the machine's reading (`sample`), the lock and the cleaning. -/
def SCRIPT_A : String := "
d=\"${SWARM_COMPUTE_DIR:-${XDG_STATE_HOME:-$HOME/.local/state}/swarm-compute}\"
op=$1; shift
trap 'exit 1' INT TERM HUP
mkdir -p \"$d/claims\" \"$d/queue\" \"$d/notes\" || exit 1
num() { case $1 in ''|*[!0-9]*) return 1;; esac; }
okid() { case $1 in ''|*[!A-Za-z0-9._-]*) echo 'bad id' >&2; exit 2;; esac; }
sample() {
  if [ \"$(uname)\" = Darwin ]; then
    ncpu=$(sysctl -n hw.ncpu); total_kb=$(( $(sysctl -n hw.memsize) / 1024 ))
    busy=$(ps -A -o %cpu | awk 'NR>1{s+=$1} END{printf(\"%.2f\", s/100)}')
    avail_kb=$(vm_stat | awk '" ++ DARWIN_MEM_AWK ++ "')
  else
    st=${SWARM_COMPUTE_STAT:-/proc/stat}
    ncpu=$(grep -c '^cpu[0-9]' \"$st\")
    if [ -n \"$SWARM_COMPUTE_BUSY\" ]; then busy=$SWARM_COMPUTE_BUSY; else
      a=$(head -n 1 \"$st\"); sleep 0.5; b=$(head -n 1 \"$st\")
      busy=$(printf '%s\\n%s\\n' \"$a\" \"$b\" | awk -v n=\"$ncpu\" '" ++ BUSY_AWK ++ "')
    fi
    mm=$(awk '/^MemTotal:/{t=$2} /^MemAvailable:/{a=$2} END{print t+0, a+0}' \"${SWARM_COMPUTE_MEM:-/proc/meminfo}\")
    total_kb=${mm% *}; avail_kb=${mm#* }
  fi
  # a reading a failed fork left empty is no idle machine
  num \"$ncpu\" && num \"$total_kb\" && num \"$avail_kb\" || exit 1
  case $busy in ''|*[!0-9.-]*) exit 1;; esac
}
# a lock over a minute old with no live pid (read into `p`; `f` set when its file was there): a younger one may have been
# taken just after the pid read
stale() {
  if p=$(cat \"$d/$1/pid\" 2>/dev/null); then f=1; else f=; p=; fi
  [ -n \"$(find \"$d/$1\" -prune -mmin +1 2>/dev/null)\" ] && { [ -z \"$p\" ] || ! kill -0 \"$p\" 2>/dev/null; }
}
# the dir $1 is held once its pid file is linked in, written whole, where none is (ln fails on one there): one that stalled
# between its mkdir and this, its dir judged stale (no pid) and broken and taken since, meets the new holder's pid and holds
# nothing
own() { echo $$ > \"$d/.pid.$$\" && ln \"$d/.pid.$$\" \"$d/$1/pid\" 2>/dev/null; o=$?; rm -f \"$d/.pid.$$\"; return $o; }
# removes $1 judged stale: one whose pid file was missing by rmdir alone, which fails once a holder that was only slow has
# linked its pid; one whose pid file was there (dead, or empty from a crash) no one else can own
unstale() { if [ -n \"$f\" ]; then rm -rf \"$d/$1\"; else rmdir \"$d/$1\" 2>/dev/null; fi; }
# a stale lock is broken only by the one holding $d/break, which re-checks the lock first: a waiter that judged it stale
# earlier cannot delete a lock taken since. A stale break (its breaker died) is removed on the same test; that removal is
# unguarded, so the one case left is a breaker and a holder both crashing and two waiters then clearing the break at once:
# one can delete the other's fresh break, and two breakers may run together (a minute-old window, never seen to matter).
# A live process's lock or break is never stale, however long it stalls (own, unstale).
lock() {
  until mkdir \"$d/lock\" 2>/dev/null && own lock; do
    if stale lock; then
      if mkdir \"$d/break\" 2>/dev/null && own break; then
        trap 'rm -rf \"$d/break\"' EXIT
        if stale lock; then unstale lock; fi
        rm -rf \"$d/break\"; trap - EXIT
      elif stale break; then unstale break; fi
    fi
    sleep 0.1
  done
  trap 'rm -rf \"$d/lock\"' EXIT
  now=${SWARM_COMPUTE_NOW:-$(date +%s)}
  num \"$now\" || exit 1
}
clean() {
  for f in \"$d\"/claims/*; do
    [ -f \"$f\" ] || continue
    read -r c m h rest < \"$f\"
    case $h in
      p*) kill -0 \"${h#p}\" 2>/dev/null || rm -f \"$f\";;
      t*) [ \"${h#t}\" -gt \"$now\" ] 2>/dev/null || rm -f \"$f\";;
      *) rm -f \"$f\";;
    esac
  done
  find \"$d/queue\" -type f -mmin +1 -exec rm -f {} +
  for f in \"$d\"/notes/*; do
    [ -f \"$f\" ] || continue
    read -r h _ < \"$f\"
    case $h in
      p*) kill -0 \"${h#p}\" 2>/dev/null || rm -f \"$f\";;
      t*) [ \"${h#t}\" -gt \"$now\" ] 2>/dev/null || rm -f \"$f\";;
      *) rm -f \"$f\";;
    esac
  done
}
caps() {
  capc=$ncpu; capm=$total_kb
  if [ -f \"$d/cap\" ]; then
    read -r cc cm < \"$d/cap\"
    if num \"$cc\"; then capc=$cc; fi
    if num \"$cm\"; then capm=$cm; fi
  fi
  resc=0; resm=0
  if [ -f \"$d/reserve\" ]; then
    read -r rcv rmv < \"$d/reserve\"
    if num \"$rcv\"; then resc=$rcv; fi
    if num \"$rmv\"; then resm=$rmv; fi
  fi
  # the room sized jobs may take: the cap, less the reservation clamped to the machine (Admit.lim)
  limc=$((ncpu - (resc < ncpu ? resc : ncpu))); if [ \"$limc\" -gt \"$capc\" ]; then limc=$capc; fi
  limm=$((total_kb - (resm < total_kb ? resm : total_kb))); if [ \"$limm\" -gt \"$capm\" ]; then limm=$capm; fi
}
"

/-- The script's second half: the ops. -/
def SCRIPT_B : String := "
try_() {
  id=$1; cores=$2; mem=$3; est=$4; holder=$5; who=$6; cmd=$7
  okid \"$id\"
  cmd=$(printf %s \"$cmd\" | tr '\\n\\t' '  ' | cut -c1-200)
  who=$(printf %s \"$who\" | tr -c 'A-Za-z0-9._:-' '_')
  if [ \"$cores\" = all ]; then mem=0; elif ! num \"$cores\" || [ \"$cores\" -lt 1 ]; then echo 'bad size' >&2; exit 2; fi
  if ! num \"$mem\" || { [ \"$est\" != - ] && ! num \"$est\"; }; then echo 'bad size' >&2; exit 2; fi
  sample; lock; clean; caps
  if [ \"$holder\" = t ]; then holder=t$((now + 900)); fi
  first=$now; osince=
  if [ -f \"$d/queue/$id\" ]; then
    read -r first _ _ s4 _ < \"$d/queue/$id\"
    case $s4 in @*) if num \"${s4#@}\"; then osince=${s4#@}; fi;; esac
  fi
  offv=0; if [ -e \"$d/off\" ]; then offv=1; fi
  # the ledger read by builtins alone: a `cat` whose fork failed (a loaded machine) gave awk part of it, and a grant past the cap
  in=; nl='\n'
  for f in \"$d\"/claims/*; do if [ -f \"$f\" ] && read -r l < \"$f\"; then in=\"${in}c $l$nl\"; fi; done
  for f in \"$d\"/queue/*; do if [ -f \"$f\" ] && read -r l < \"$f\"; then in=\"${in}q ${f##*/} $l$nl\"; fi; done
  dec=$(printf %s \"$in\" |
    LC_ALL=C awk -v now=\"$now\" -v ncpu=\"$ncpu\" -v total=\"$total_kb\" -v busy=\"$busy\" -v avail=\"$avail_kb\" -v capc=\"$capc\" -v capm=\"$capm\" \\
      -v resc=\"$resc\" -v resm=\"$resm\" -v limc=\"$limc\" -v limm=\"$limm\" -v off=\"$offv\" -v id=\"$id\" -v first=\"$first\" -v since=\"$osince\" \\
      -v cores=\"$cores\" -v mem=\"$mem\" -v est=\"$est\" '" ++ ADMIT_AWK ++ "')
  case $dec in
    ok*)
      set -- $dec
      if [ \"$est\" = - ]; then e=; else e=\"~$est \"; fi
      printf '%s %s %s %s %s%s %s\\n' \"$2\" \"$3\" \"$holder\" \"$now\" \"$e\" \"$who\" \"$cmd\" > \"$d/claims/.$id\" && mv \"$d/claims/.$id\" \"$d/claims/$id\" || exit 1
      rm -f \"$d/queue/$id\";;
    wait*)
      set -- $dec
      dec=\"$1 $2 $3 $4\"
      if [ \"$5\" = - ]; then s=; else s=\"@$5 \"; fi
      if [ \"$cores\" = all ]; then echo \"$first all 0 $s$who\" > \"$d/queue/$id\"; else echo \"$first $cores $mem $s$who\" > \"$d/queue/$id\"; fi;;
    '') exit 1;;
    *) rm -f \"$d/queue/$id\";;
  esac
  echo \"$dec\"
}
case $op in
  try) try_ \"$@\";;
  drop) okid \"$1\"; rm -f \"$d/claims/$1\" \"$d/queue/$1\";;
  # the claim's holder becomes pid $2, or with `t` a timed holder's 15 minutes start again (a pid's claim is kept as it is);
  # a claim gone (lapsed, its holder dead, or dropped) fails with exit 3
  hold)
    okid \"$1\"
    if [ \"$2\" != t ] && ! num \"$2\"; then echo 'bad pid' >&2; exit 2; fi
    lock; clean
    f=\"$d/claims/$1\"
    if [ ! -f \"$f\" ] || ! read -r c m h rest < \"$f\"; then echo \"no claim $1\" >&2; exit 3; fi
    if [ \"$2\" = t ]; then
      case $h in t*) nh=t$((now + 900));; *) exit 0;; esac
    else nh=p$2; fi
    printf '%s %s %s %s\\n' \"$c\" \"$m\" \"$nh\" \"$rest\" > \"$d/claims/.$1\" && mv \"$d/claims/.$1\" \"$f\";;
  # a display-only note: holds no cores and no place in line; `qadd id owner who est ttl pid cmd` (est, pid: - for none)
  qadd)
    id=$1; owner=$2; who=$3; est=$4; ttl=$5; pid=$6; cmd=$7
    okid \"$id\"
    if ! num \"$ttl\" || [ \"$ttl\" -lt 1 ] || { [ \"$est\" != - ] && ! num \"$est\"; } || { [ \"$pid\" != - ] && ! num \"$pid\"; }; then echo 'bad size' >&2; exit 2; fi
    cmd=$(printf %s \"$cmd\" | tr '\\n\\t' '  ' | cut -c1-200)
    who=$(printf %s \"$who\" | tr -c 'A-Za-z0-9._:-' '_')
    if [ \"$owner\" = - ]; then owner=${USER:-${LOGNAME:-human}}; fi
    owner=$(printf %s \"$owner\" | tr -c 'A-Za-z0-9._:-' '_')
    lock; clean
    if [ \"$pid\" != - ]; then holder=p$pid; else holder=t$((now + ttl)); fi
    since=$now
    if [ -f \"$d/notes/$id\" ]; then read -r _ _ since _ < \"$d/notes/$id\"; fi
    printf '%s %s %s %s %s %s\\n' \"$holder\" \"$est\" \"$since\" \"$who\" \"$owner\" \"$cmd\" > \"$d/notes/.$id\" && mv \"$d/notes/.$id\" \"$d/notes/$id\";;
  qrm) okid \"$1\"; rm -f \"$d/notes/$1\";;
  ls)
    sample; lock; clean; caps
    offv=0; if [ -e \"$d/off\" ]; then offv=1; fi
    rcv=$resc; if [ \"$rcv\" -gt \"$ncpu\" ]; then rcv=$ncpu; fi
    rmv=$resm; if [ \"$rmv\" -gt \"$total_kb\" ]; then rmv=$total_kb; fi
    echo \"$ncpu $busy $total_kb $avail_kb $capc $capm $offv $rcv $rmv\"
    for f in \"$d\"/claims/*; do if [ -f \"$f\" ]; then printf 'c %s ' \"${f##*/}\"; cat \"$f\"; fi; done
    for f in \"$d\"/queue/*; do if [ -f \"$f\" ]; then printf 'q %s ' \"${f##*/}\"; cat \"$f\"; fi; done
    for f in \"$d\"/notes/*; do if [ -f \"$f\" ]; then printf 'n '; cat \"$f\"; fi; done;;
  cap)
    # `=` keeps that field as it is
    old='- -'; if [ -f \"$d/cap\" ]; then old=$(cat \"$d/cap\"); fi
    oc=${old% *}; om=${old#* }
    nc=$1; nm=$2
    if [ \"$nc\" = = ]; then nc=$oc; fi
    if [ \"$nm\" = = ]; then nm=$om; fi
    for v in \"$nc\" \"$nm\"; do if [ \"$v\" != - ] && ! num \"$v\"; then echo 'bad cap' >&2; exit 2; fi; done
    echo \"$nc $nm\" > \"$d/cap.tmp.$$\" && mv \"$d/cap.tmp.$$\" \"$d/cap\";;
  reserve)
    for v in \"$1\" \"$2\"; do if ! num \"$v\"; then echo 'bad reserve' >&2; exit 2; fi; done
    if [ \"$1\" -eq 0 ] && [ \"$2\" -eq 0 ]; then rm -f \"$d/reserve\"
    else echo \"$1 $2\" > \"$d/reserve.tmp.$$\" && mv \"$d/reserve.tmp.$$\" \"$d/reserve\"; fi;;
  off) : > \"$d/off\";;
  on) rm -f \"$d/off\";;
  *) echo \"unknown op: $op\" >&2; exit 2;;
esac
"

/-- The script: `sh -c SCRIPT sh <op> <args…>`; ops `try`, `drop`, `hold`, `ls`, `cap`, `off`, `on`. -/
def SCRIPT : String := SCRIPT_A ++ SCRIPT_B

/-- What `try` answered. -/
inductive Try
  /-- granted: the cores and memory the claim holds (an exclusive claim's are the script's) -/
  | ok (cores mem_kb : Int)
  | wait (cores mem_kb : Int) (ahead : Int)
  | never (cap_cores cap_mem_kb : Int)
  | off
  /-- the machine did not answer, or not in words -/
  | gone
  deriving BEq, Repr

/-- The script's `try` line. -/
def parseTry (s : String) : Try :=
  match words s with
  | ["ok", c, g] => match parseInt c, parseInt g with
    | some c, some g => .ok c g
    | _, _ => .gone
  | ["wait", a, b, c] => match parseInt a, parseInt b, parseInt c with
    | some a, some b, some c => .wait a b c
    | _, _, _ => .gone
  | ["never", a, b] => match parseInt a, parseInt b with
    | some a, some b => .never a b
    | _, _ => .gone
  | ["off"] => .off
  | _ => .gone

/-- The argv that runs the script's op on a machine (none: here). -/
def opArgv (mach : Option String) (args : List String) : List String :=
  match mach with
  | none => ["sh", "-c", SCRIPT, "sh"] ++ args
  | some n => ["hc", "exec", "--on", n, "--timeout", "20", "sh", "-c", SCRIPT, "sh"] ++ args

/-- Runs the script's op on a machine (none: here): its exit code and stdout, none when it did not start. -/
def callRaw {m : Type → Type} [Monad m] (h : Host m) (mach : Option String) (args : List String) : m (Option (Int × String)) :=
  h.run (opArgv mach args)

/-- Runs the script's op on a machine (none: here) and returns its stdout; none when it failed or did not answer. -/
def call {m : Type → Type} [Monad m] (h : Host m) (mach : Option String) (args : List String) : m (Option String) := do
  return (← callRaw h mach args).bind fun (c, o) => if c == 0 then some o else none

/-- Removes a claim and ticket (their absence is no error). -/
def release {m : Type → Type} [Monad m] (h : Host m) (mach : Option String) (id : String) : m Unit :=
  discard <| call h mach ["drop", id]

/-- Makes pid `pid` (on that machine) the holder of claim `id`: false when the claim is gone (it lapsed, its holder died,
or it was dropped). -/
def hold {m : Type → Type} [Monad m] (h : Host m) (mach : Option String) (id : String) (pid : Int) : m Bool := do
  return (← call h mach ["hold", id, toString pid]).isSome

/-- Starts a timed claim's 15 minutes again (a claim held by a pid is kept as it is): false when the claim is gone (exit
3), not when the machine did not answer. -/
def renew {m : Type → Type} [Monad m] (h : Host m) (mach : Option String) (id : String) : m Bool := do
  return (← callRaw h mach ["hold", id, "t"]).all (·.1 != 3)

end Claims
