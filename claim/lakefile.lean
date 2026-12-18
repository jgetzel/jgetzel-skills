import Lake
open Lake DSL

/-- Compute claims: the ledger, admission, and the `claim` tool. -/
package claim

@[default_target]
lean_lib Claims

/-- The `#guard`s of the ledger's pure parts, checked when this builds. -/
@[default_target]
lean_lib ClaimTests where
  roots := #[`ClaimTests.Harness, `ClaimTests.Text, `ClaimTests.Fake, `ClaimTests.Ledger, `ClaimTests.Store, `ClaimTests.Cli, `ClaimTests.Spec, `ClaimTests.Config, `ClaimTests.Json, `ClaimTests.Wrap, `ClaimTests.Job, `ClaimTests.Drain, `ClaimTests.Plugin, `ClaimTests.Shapes, `ClaimTests.Skill]

@[default_target]
lean_exe claim where
  root := `Main

/-- The store's cases and `claim`'s own, run by check.sh: `claim-tests [pattern]` (TestMain.lean). -/
@[default_target]
lean_exe «claim-tests» where
  root := `TestMain
