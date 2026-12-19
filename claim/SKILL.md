---
name: claim
description: "Share a machine's cores and memory with claim: run builds, test suites, benchmarks and other heavy commands under a sized claim, here or on another configured machine, and read what others hold. Use before running any command that keeps several cores busy for more than a few seconds, when such a command waits for room, or when asked about claim, its claims or its machines."
---

# claim: share a machine's cores and memory fairly

claim keeps a ledger of the cores and memory that commands have claimed on each machine. A command run under claim
waits until its claim fits, so heavy commands take turns instead of oversubscribing the machine.

## When to use it

Run any command that keeps several cores busy for more than a few seconds under claim: builds, test suites,
benchmarks, linkers, bulk conversions. Do not run such work outside claim, and do not start it in the background
behind claim's back. Light commands (listing files, git status, a one-core script that ends in seconds) need none.

## Run a command

```sh
claim run --cores 4 --mem 8 -- make -j{cores}
```

The command starts when 4 cores and 8 GiB are free, runs at the lowest priority, and the claim ends with it. Its
stdout, stderr and exit code are the command's own. In the command's words, `{cores}` is the granted core count,
`{mem}` the granted memory in whole MiB and `{claim}` the claim's id, so the command uses what it claimed:

```sh
claim run --cores 8 --mem 16 -- ninja -j{cores}
claim run --cores 4 --mem 8 -- cargo build -j {cores}
claim run --cores 2 --mem 6 -- java -Xmx{mem}m -jar tool.jar
```

Write `{{` and `}}` for a literal brace. Without `--cores` and `--mem` the settings' defaults apply (2 cores, 2G).
`--mem` takes a number of GiB, or a size such as 512M. `--who NAME` labels the claim for others to read in the show.

## Sizing

- Ask for the cores the command can really use (its `-j` or thread count) and for the memory it peaks at, with a
  little room. Asking for less than it uses slows everyone; asking for more makes you and others wait longer.
- Memory over the claim is stopped where the machine enforces it (the show says whether it does), with a message:
  ask for more with `--mem` and run it again.
- Where it enforces cores, a job gets at most its claimed cores' CPU time: give the tool `{cores}` as its thread or
  job count, as in `make -j{cores}` or `env LEAN_NUM_THREADS={cores} lake build` (Lake has no `-j`; the variable sets
  how many modules it builds at once). More threads share the same CPU time: they gain little and cost memory.
- Where it enforces memory, run ends with a line on stderr such as `claim: peak 3.1G of the 8.0G claim; 3.9 of 4
  cores on average, throttled 41% of the time` (wait says it too; `wait --json` has `peak_kb`, `cpu_usec` and
  `wall_usec`): size the next `--mem` from the peak. A job throttled much of the time wanted more CPU than its
  cores: claim more cores or give it fewer threads.
- `--cores all` claims the whole machine alone, for timing runs; use it only when others must not disturb the numbers.
- `--est 10m` says how long the command takes (a bare number is seconds): a short job may then start ahead of older
  waiters it cannot delay.
- While it waits, run says on stderr what it waits for. A default size over the machine's cap is lowered to it.

## Nested runs

A command that run started may itself call run. The inner run joins the outer claim at once, with the outer size in
`{cores}` and `{mem}`: it neither waits nor claims twice. Wrap the outermost heavy command; wrapping its inner steps
as well does no harm.

## Several steps under one claim

```sh
claim take --cores 8 --mem 16 --ttl 30m --json
claim run --claim ID --keep -- make -j{cores}
claim run --claim ID -- ./run-tests
```

take waits for room, then holds the claim for `--ttl` (15m by default) with no process. It prints the machine and the
id (ID above), or with `--json` `{v,machine,id,cores,mem_kb,expires}`. `run --claim` uses that claim's size; with
`--keep` it times the claim anew at the end, without it the claim ends there, whether the command started or not.

```sh
claim renew ID --ttl 30m
claim drop ID
```

renew extends a claim from now, drop ends it: drop a claim you are done with. `take --no-wait` tries once and prints
the state (waiting, never or off), or the grant, and keeps a place in line.

## Other machines

```sh
claim run --on any --detach --cores 8 --mem 16 -- make -j{cores}
claim wait JOB@M
claim log -f JOB@M
```

`--on NAME` runs on one configured machine, `--on any` on here or the one with the most idle cores that has room.
`--dir DIR` is the working directory there (it must exist; no files are copied). Without `--detach` the output and
exit code come back here as for a local run, and the job goes on if this connection ends. With `--detach` run prints
the job's id at once (JOB@M, or JOB for here; `--json` gives `{v,machine,claim,job}`). wait waits for the job and
exits with its code, and can be asked again; log prints its output, `-f` follows it to the end.

## Looking

```sh
claim show --json
claim version --json
claim -h
```

show gives each machine's cores, memory, claims (who, size, age, command) and the places waiting in line, and whether
the machine is off or draining; use it to see what a wait is for. `-h` lists every command and flag.

## Exit codes

- 0: it worked.
- 1: an error (a message on stderr).
- 2: the command line is wrong.

run and wait exit with the job's own code, except:

- 75: the machine was drained for its owner and the job was stopped. Do not retry there at once: use `--on any`,
  another machine, or wait and ask again later.
- 255: the job never ran, or was lost: nothing can fit (more than the machine's cap), the machine is off or does not
  answer, or (wait) the job's supervisor and processes are gone without an exit code. Read stderr; `wait --json` says
  exited, drained or lost. Lower `--cores` or `--mem`, or pick another machine, before trying again.
- 127: the command was not found.

## Etiquette

- Do not hold claims idle: end a claim when the work is done, keep `--ttl` short and renew it only while in use.
- Do not claim more than the command uses, and do not claim the whole machine without need.
- Do not run heavy work outside claim, and do not drop another person's claim.
- If a wait is long, say so and carry on with something light; do not start the same work another way.
