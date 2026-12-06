use std::process::Command;

#[test]
fn rooms_delivers_the_newest_value_to_fast_and_slow_readers() {
    let out = Command::new(env!("CARGO_BIN_EXE_query-sync-bench"))
        .args(["rooms", "--n", "3", "--t", "1", "--slow", "1"])
        .output()
        .unwrap();
    assert!(out.status.success(), "{out:?}");
    let line = String::from_utf8(out.stdout).unwrap();
    assert_eq!(line.lines().count(), 1, "{line}");
    assert!(line.contains(" fast_newest=1 "), "{line}");
    assert!(line.contains(" slow_newest=1 "), "{line}");
}
