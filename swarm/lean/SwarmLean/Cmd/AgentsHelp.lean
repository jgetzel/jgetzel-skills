namespace SwarmLean.Cmd.Agents

/-! The `-h` texts of the agent and machine commands, as argparse prints them from main.lua's parser. -/

/-- `swarm spawn -h`. -/
def helpSpawn : String :=
  "Usage: swarm spawn [-h] [--model <model>]\n       [--effort {low,medium,high,xhigh,max}] [--stay <stay>]\n       [--task <task>] [--role <role>] [--attach <attach>] [--base <base>] [--full]\n       <name>\n       [<task>] ...\n\nStarts a peer agent in a new tab of the swarm's space, in its own worktree when --task names a task with a\nrepo. Refused at the swarm's agent max (`swarm board` shows it).\n\nArguments:\n   name\n   task\n\nOptions:\n   -h, --help            Show this help message and exit.\n   --model <model>       default: sonnet\n   --effort {low,medium,high,xhigh,max}\n                         claude --effort for the new agent (default: its settings)\n   --stay <stay>         what the new agent waits for: watchd won't end it while it stays\n   --task <task>         claim this board task for the new agent before launching\n   --role <role>         the new agent's role label (`swarm role`)\n   --attach <attach>     start it read-only in this swarm workspace instead of making it a worktree\n   --base <base>         ref its worktree starts from (default: .claude/swarm.json spawn.base, else the task base); fetched, missing falls back\n   --full                every skill, plugin and MCP connector (default: the lean profile, SKILL.md)"

/-- `swarm join -h`. -/
def helpJoin : String :=
  "Usage: swarm join [-h] [--model <model>] [--takeover] [<name>]\n\nBinds <name> (default $SWARM_NAME) to this terminal in the swarm this command acts on and labels the\nterminal swarm=<swarm>. A communicator <x>-comms with no --swarm, $SWARM, agent row or label naming one makes swarm\n<x> (the folder's repo its repo) or joins it.\n\nArguments:\n   name\n\nOptions:\n   -h, --help            Show this help message and exit.\n   --model <model>\n   --takeover            move a live binding of this name to this terminal"

/-- `swarm leave -h`. -/
def helpLeave : String :=
  "Usage: swarm leave [-h] [<name>]\n\nArguments:\n   name\n\nOptions:\n   -h, --help            Show this help message and exit."

/-- `swarm end -h`. -/
def helpEnd : String :=
  "Usage: swarm end [-h] [--force] <agent>\n\ncommunicator: end an agent's terminal (not its worktree); checks it is idle with work landed\n\nArguments:\n   agent\n\nOptions:\n   -h, --help            Show this help message and exit.\n   --force               skip the checks"

/-- `swarm endable -h`. -/
def helpEndable : String :=
  "Usage: swarm endable [-h] [--why] [<agent>]\n\nexit 0 if nothing keeps the agent from being ended by watchd, else 1\n\nWhat keeps an agent: a claim, a lock, a dirty worktree, commits not on its base. Your Stop hook blocks a stop for\nthe same reasons. Change state, don't argue: finish and land (`task done`); or drop (`task release`, then commit,\nignore or delete what is listed; a pushed branch hands off commits); or declare the wait (`task block <id> \"<q>\"`,\n`stay \"<what>\" --until <cond>`). A background job of your own lets the stop through: wait on it by its completion\nnotification or PID, never `pgrep -f <script>` (peers run the same scripts) or a sleep loop.\n\nArguments:\n   agent\n\nOptions:\n   -h, --help            Show this help message and exit.\n   --why                 print every reason"

/-- `swarm who -h`. -/
def helpWho : String :=
  "Usage: swarm who [-h]\n\nThe agents of the swarm this command acts on.\n\nOptions:\n   -h, --help            Show this help message and exit."

/-- `swarm role -h`. -/
def helpRole : String :=
  "Usage: swarm role [-h] [<text>] ...\n\nSays what you do, in a few words (implementer, reviewer, lander, planner, …), when it changes.\n\nArguments:\n   text\n\nOptions:\n   -h, --help            Show this help message and exit."

/-- `swarm stay -h`. -/
def helpStay : String :=
  "Usage: swarm stay [-h] [--end] [--until <until>] [<text>] ...\n\nArguments:\n   text\n\nOptions:\n   -h, --help            Show this help message and exit.\n   --until <until>       what ends the wait, and wakes you: job:<id> (a swarm run job ends), task:<id> (done or released), msg:<agent>, ci (the next CI result on the base), time:<HH:MM> (UTC). A stay names the wait, not the plan; without --until it is a free-text stay and gets a liveness check after 15 min\n   --end                 clear it: judged as any agent again; `--end NAME` clears NAME's (human or the communicator)\n\nA compaction ends your stay (watchd says so); set it again if it still holds."

/-- `swarm limits -h`. -/
def helpLimits : String :=
  "Usage: swarm limits [-h] [--min <min>] [--max <max>]\n       [--ctx-nudge <ctx_nudge>] [--ctx-compact <ctx_compact>]\n       [--compact-stayers {on,off}]\n       [--reuse-below <reuse_below>]\n       [--reviewers <reviewers>]\n\nThe knobs of the swarm this command acts on (`--swarm`, $SWARM, ...); live counts are its agents.\n\nOptions:\n   -h, --help            Show this help message and exit.\n   --min <min>           auto-spawn number: watchd staffs tasks until this many agents are live\n   --max <max>           agent max: `swarm spawn` refuses at this many live agents\n   --ctx-nudge <ctx_nudge>\n                         context in tokens from which watchd nudges an agent to compact itself and claims are\n                         refused (default 325000; 0: off)\n   --ctx-compact <ctx_compact>\n                         context in tokens from which watchd compacts an idle agent (default 400000; 0: off)\n   --compact-stayers {on,off}\n                         on: the communicator and agents with a stay are compacted too, not only nudged\n                         (default off)\n   --reuse-below <reuse_below>\n                         context in tokens under which an agent done with a task is offered related startable\n                         tasks (lineage, a shared label) before it is ended (default 0: off)\n   --reviewers <reviewers>\n                         fresh reviewers watchd keeps live, beside the auto-spawn number and within the max, for\n                         review tasks of repos with `review` on in .claude/swarm.json (default 0: none; the\n                         communicator or the user only)"

/-- `swarm away -h`. -/
def helpAway : String :=
  "Usage: swarm away [-h] [--back] [<note>] ...\n\nArguments:\n   note\n\nOptions:\n   -h, --help            Show this help message and exit.\n   --back                the user is back: print what waits for them"

/-- `swarm machine -h`. -/
def helpMachine : String :=
  "Usage: swarm machine [-h]\n\nThis machine's memory and load, memory per owner, then the other machines: the note the hooks show. Read it\nbefore a build or test.\n\nOptions:\n   -h, --help            Show this help message and exit."

/-- `swarm new -h`. -/
def helpNew : String :=
  "Usage: swarm new [-h] [--repo <repo>]... [--comms <comms>] <name>\n\nArguments:\n   name                  the swarm's name (a communicator <name>-comms joins it)\n\nOptions:\n   -h, --help            Show this help message and exit.\n   --repo <repo>         a repo its auto-spawn staffs from (repeatable)\n   --comms <comms>       its communicator"

/-- `swarm swarms -h`. -/
def helpSwarms : String :=
  "Usage: swarm swarms [-h]\n\nThe machine's swarms: communicator, live agents, repos.\n\nOptions:\n   -h, --help            Show this help message and exit."

end SwarmLean.Cmd.Agents
