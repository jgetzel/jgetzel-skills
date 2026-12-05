namespace SwarmLean.Cmd

/-! The `-h` texts of ci, cost, run, state and watch, as argparse prints them from main.lua's parser. -/

/-- `swarm ci -h`. -/
def helpCi : String :=
  "Usage: swarm ci [-h] [--wait] [--timeout <timeout>] [--poll <poll>]\n       [<sha>]\n\nThe CI runs watchd polled for the folder's repo that include <sha>: exit 0 green, 1 red, 2 pending.\n\nArguments:\n   sha                   default: HEAD\n\nOptions:\n   -h, --help            Show this help message and exit.\n   --wait                block until a finished run includes it\n   --timeout <timeout>\n   --poll <poll>"

/-- `swarm cost -h`. -/
def helpCost : String :=
  "Usage: swarm cost [-h] [--top] [--repo <repo>] [--all-repos]\n       [<words>] ...\n\nArguments:\n   words\n\nOptions:\n   -h, --help            Show this help message and exit.\n   --top\n   --repo <repo>\n   --all-repos"

/-- `swarm pr -h`. -/
def helpPr : String :=
  "Usage: swarm pr [-h] <command> ...\n\nCommands:\n   merge-when-green      squash-merge PRs once their checks are green\n\nOptions:\n   -h, --help            Show this help message and exit."

/-- `swarm pr merge-when-green -h`. -/
def helpPrMergeWhenGreen : String :=
  "Usage: swarm pr merge-when-green [-h] [--every <every>] [--polls <polls>] <prs> ...\n\nArguments:\n   prs\n\nOptions:\n   -h, --help            Show this help message and exit.\n   --every <every>       seconds between polls (default 180)\n   --polls <polls>       polls before giving up (default 40: 2 h)\n\nSquash-merges each PR whose head has all checks COMPLETED with SUCCESS or SKIPPED and is MERGEABLE, passing that head's sha\nto --match-head-commit, so a later push is not merged untested. Exits 0 when all are merged, else 1 with what is left."

/-- `swarm run -h`. -/
def helpRun : String :=
  "Usage: swarm run [-h] [--no-devshell] [--detach] [--on <on>] [--cores <cores>] [--mem <mem>]\n       [--env NAME[=VAL]]\n\nOptions:\n   -h, --help            Show this help message and exit.\n   --no-devshell         run the command as it is, without entering the flake's dev shell
   --detach              return once the job is claimed and started (\"job jN started on …\"), and run the rest in the background: its end line (plus the log\'s tail when the exit is not 0) comes as a message to you, else to its task, else to the communicator; `swarm stay --until job:N` waits for it\n   --on <on>             an hc machine (`hc machine ls`); default: here, then run.machines in .claude/swarm.json\n   --cores <cores>       cores to claim (default: from the newest 10 runs in `swarm cost` history, else 2; lowered to a cap\n                         it is over), or `all`: the whole machine, alone\n                         (waits for no other claim, no reservation and no unclaimed use; not with --mem). A job\n                         holding a claim, above all `all`, must not wait on anything that needs a claim on the same\n                         machine (another agent's job, a CI run): it would wait behind its own claim for ever (j16162).\n                         watchd tells you and the waiters' communicators once your claim has kept others waiting\n                         `watchd --claim-wait` minutes (default 30)\n   --mem <mem>           GiB to claim (default: the newest 10 runs' peak plus a quarter, else 2); given explicitly it also\n                         caps the job at that many GiB with swap off on Linux (systemd user scope), a defaulted one only\n                         reserves; macOS has no cap. When unclaimed use leaves too little for 2 minutes even with every\n                         claim ended, a defaulted one is lowered to what is free and a given one is refused (exit 255)\n   --env NAME[=VAL]      also pass this variable (repeatable)\n\nClaims the cores and memory on a machine (waiting for room, in order; the machines are read again each minute while it waits), runs the command there at the lowest CPU and I/O\npriority and releases them. A command with history carries its 90th-percentile wall time (`~5m`), which lets it start\nbefore an older waiter that cannot start sooner; one without waits its turn.\nThe job gets SWARM_CORES, SWARM_MEM_KB, MAKEFLAGS=-j<cores>, CARGO_BUILD_JOBS and NIX_BUILD_CORES, and SWARM_JOB_ID and\nSWARM_JOB_MACHINE (the job's id and machine). A `swarm run` started inside a local job (SWARM_JOB_ID set, the same machine, no --on)\nclaims nothing: it runs inside the parent's claim with the parent's SWARM_CORES, recorded as a job with a \"parent\".\nThe command runs in the repo flake's dev shell (`devShells.default`, cached as a profile), so the repo's tools are on\nPATH; not with --no-devshell, IN_NIX_SHELL set, a command starting with `nix develop|shell|run`, or `run.devshell`\nfalse in .claude/swarm.json. Run it in the background and don't poll; a long one with --detach."

/-- `swarm job -h`. -/
def helpJob : String :=
  "Usage: swarm job [-h] <command> ...\n\nCommands:\n   record                record a job that ran elsewhere, or inside another job's claim\n\nOptions:\n   -h, --help            Show this help message and exit."

/-- `swarm job record -h`. -/
def helpJobRecord : String :=
  "Usage: swarm job record [-h] --who <who> [--task <task>] [--parent <parent>] [--machine <machine>]\n       [--cores <cores>] [--start <start>] --wall <wall> [--cpu <cpu>] [--peak-kb <peak-kb>]\n       --exit <exit> [--log <log>] -- <cmd…>\n\nOptions:\n   -h, --help            Show this help message and exit.\n   --who <who>           the agent the job is for\n   --task <task>         its task (default: who's claimed task)\n   --parent <parent>     the job whose claim it ran in, jN or N (default: $SWARM_JOB_ID)\n   --machine <machine>   where it ran (default: this machine)\n   --cores <cores>       cores it had\n   --start <start>       when it started, unix seconds (default: now minus --wall)\n   --wall <wall>         seconds it took\n   --cpu <cpu>           CPU seconds it used (0 or none: no reading)\n   --peak-kb <peak-kb>   its peak memory in KiB (0 or none: no reading)\n   --exit <exit>         its exit code, or lost\n   --log <log>           a file copied to jobs/<jid>/log\n\nA job that ran inside another job's claim (the timing queue's) gets a job id, job-start and job-end events and a `swarm cost`\nrow of its own, so `swarm run` sizes the next run of the same command from it. Claims nothing, runs nothing. Prints `recorded jN`."

/-- `swarm compute -h`. -/
def helpCompute : String :=
  "Usage: swarm compute [-h] [--json] [--cores <cores>] [--mem <mem>] [--id <id>]\n       [--who <who>] [--est <est>] [--ttl <ttl>] [--pid <pid>] [--owner <owner>]\n       [<words>] ... [-- <cmd>...]\n\nArguments:\n   words                 cap <machine|here>, reserve <machine|here> <cores>, off <machine|here> or on <machine|here>, queue add <machine|here> (with --id, --who and the command after --) or queue rm <machine|here> <id>;\n                         one machine (here or hc's name): its claims only; none: the claims on every machine\n\nOptions:\n   -h, --help            Show this help message and exit.\n   --json\n   --cores <cores>       cap: cores `swarm run` may claim, N or all\n   --mem <mem>           cap: GiB `swarm run` may claim, or all; reserve: GiB kept for you (default 0)\n   --id <id>             queue add: the entry's id; --who <who>: who it is for; --est <est>: seconds it will take; --ttl <ttl>: seconds\n                         until it lapses unless renewed (default 900); --pid <pid>: instead, lapse when this local pid is gone;\n                         --owner <owner>: what keeps it (default the user)\n\nqueue add shows a waiting job under the machine, display only: it holds no cores and no place in line; add it again to renew it.\n\ncap is the standing limit; reserve is the temporary one, the part of the machine kept for you now (`reserve here 0` lifts it):\nclaims wait for the rest, and a larger one waits without holding back smaller ones."

/-- `swarm state -h`. -/
def helpState : String :=
  "Usage: swarm state [-h] --json\n       [--view {activity,agents,board,graph,overview,summary,swarms,system}]\n       [--agent <agent>] [--task <task>] [--before <before>]\n\nOptions:\n   -h, --help            Show this help message and exit.\n   --json\n   --view {activity,agents,board,graph,overview,summary,swarms,system}\n                         only what that panel view shows (default: everything);\n                         swarms: every swarm on this machine, with its agents and tasks;\n                         graph: also every task with a dependency or that is one\n   --agent <agent>       also the detail pane's messages and events for this agent\n   --task <task>         also that task's body, events and the messages that name it\n   --before <before>     the next page: board, done and dropped tasks numbered below it;\n                         agents, ended agents that ended before it (unix seconds)"

/-- `swarm events -h`. -/
def helpEvents : String :=
  "Usage: swarm events [-h] --json [--since <since>] [--limit <limit>]\n\nThe machine's events, oldest first, each with its swarm, repo and task.\n\nOptions:\n   -h, --help            Show this help message and exit.\n   --json\n   --since <since>       only the events after this id (default: the newest <limit>)\n   --limit <limit>       at most this many (default 500); `more` says when the limit cut them"

/-- `swarm watch -h`. -/
def helpWatch : String :=
  "Usage: swarm watch [-h] [--tail <tail>] [--once]\n\nOptions:\n   -h, --help            Show this help message and exit.\n   --tail <tail>\n   --once"

end SwarmLean.Cmd
