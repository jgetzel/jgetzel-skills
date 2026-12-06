use query_sync_core::{records, streams};
use serde::{Deserialize, Serialize};
use serde_json::Value;

#[derive(Clone, Debug, PartialEq, Serialize, Deserialize)]
#[serde(tag = "type", rename_all = "snake_case")]
pub enum Request {
    Hello {
        token: String,
    },
    Push {
        scope: String,
        id: String,
        changes: Vec<(String, Option<Value>)>,
    },
    Pull {
        scope: String,
        since: u64,
        queries: Vec<String>,
        pending: Vec<String>,
    },
    Watch {
        scope: String,
    },
    Append {
        scope: String,
        op: String,
        payload: Value,
    },
    Subscribe {
        scope: String,
        after: u64,
    },
    Join {
        scope: String,
        value: Value,
    },
    Update {
        scope: String,
        counter: u64,
        value: Value,
    },
    Close {
        scope: String,
        kind: Kind,
    },
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum Kind {
    Records,
    Streams,
    Rooms,
}

#[derive(Clone, Debug, PartialEq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum Outcome {
    Applied { cursor: u64 },
    Refused { reason: String },
}

#[derive(Clone, Debug, PartialEq, Serialize, Deserialize)]
pub struct Event {
    pub seq: u64,
    pub op: String,
    pub payload: Value,
}

#[derive(Clone, Debug, PartialEq, Serialize, Deserialize)]
pub struct Snapshot {
    pub seq: u64,
    pub state: Value,
}

#[derive(Clone, Debug, PartialEq, Serialize, Deserialize)]
#[serde(tag = "type", rename_all = "snake_case")]
pub enum Message {
    Welcome {
        user: String,
    },
    Pushed {
        scope: String,
        id: String,
        outcome: Outcome,
    },
    Pulled {
        scope: String,
        cursor: u64,
        acks: Vec<(String, Outcome)>,
        answers: Vec<(String, Vec<(String, Value)>)>,
    },
    Watching {
        scope: String,
    },
    Hint {
        scope: String,
        cursor: u64,
    },
    Appended {
        scope: String,
        op: String,
        seq: u64,
    },
    Catchup {
        scope: String,
        snapshot: Option<Snapshot>,
        events: Vec<Event>,
        #[serde(default, skip_serializing_if = "std::ops::Not::not")]
        more: bool,
    },
    Event {
        scope: String,
        #[serde(flatten)]
        event: Event,
    },
    Joined {
        scope: String,
        state: Vec<(String, Value)>,
    },
    Room {
        scope: String,
        changed: Vec<(String, Value)>,
        left: Vec<String>,
    },
    Revoked {
        scope: String,
    },
    Closed {
        scope: String,
        kind: Kind,
    },
    Denied {
        scope: String,
        reason: String,
    },
}

pub(crate) fn bytes(v: &Value) -> Vec<u8> {
    serde_json::to_vec(v).expect("a Value serializes")
}

pub(crate) fn value(b: &[u8]) -> Value {
    serde_json::from_slice(b).unwrap_or(Value::Null)
}

impl From<records::Outcome> for Outcome {
    fn from(o: records::Outcome) -> Outcome {
        match o {
            records::Outcome::Applied { cursor } => Outcome::Applied { cursor },
            records::Outcome::Refused { reason } => Outcome::Refused { reason },
        }
    }
}

impl From<streams::Event<Vec<u8>>> for Event {
    fn from(e: streams::Event<Vec<u8>>) -> Event {
        Event {
            seq: e.seq,
            op: e.op,
            payload: value(&e.payload),
        }
    }
}

impl From<streams::Snapshot<Vec<u8>>> for Snapshot {
    fn from(s: streams::Snapshot<Vec<u8>>) -> Snapshot {
        Snapshot {
            seq: s.seq,
            state: value(&s.state),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use serde_json::json;

    fn pins<T: Serialize + for<'a> Deserialize<'a> + PartialEq + std::fmt::Debug>(
        msg: T,
        wire: &str,
    ) {
        assert_eq!(serde_json::to_string(&msg).unwrap(), wire);
        assert_eq!(serde_json::from_str::<T>(wire).unwrap(), msg);
    }

    #[test]
    fn requests_round_trip_as_pinned_json() {
        let s = || "board".to_string();
        pins(
            Request::Hello {
                token: "u.9.ab".into(),
            },
            r#"{"type":"hello","token":"u.9.ab"}"#,
        );
        pins(
            Request::Push {
                scope: s(),
                id: "w1".into(),
                changes: vec![("title".into(), Some(json!("A"))), ("old".into(), None)],
            },
            r#"{"type":"push","scope":"board","id":"w1","changes":[["title","A"],["old",null]]}"#,
        );
        pins(
            Request::Pull {
                scope: s(),
                since: 3,
                queries: vec!["".into()],
                pending: vec!["w1".into()],
            },
            r#"{"type":"pull","scope":"board","since":3,"queries":[""],"pending":["w1"]}"#,
        );
        pins(
            Request::Watch { scope: s() },
            r#"{"type":"watch","scope":"board"}"#,
        );
        pins(
            Request::Append {
                scope: s(),
                op: "o1".into(),
                payload: json!({"x": 1}),
            },
            r#"{"type":"append","scope":"board","op":"o1","payload":{"x":1}}"#,
        );
        pins(
            Request::Subscribe {
                scope: s(),
                after: 7,
            },
            r#"{"type":"subscribe","scope":"board","after":7}"#,
        );
        pins(
            Request::Join {
                scope: s(),
                value: json!([1, 2]),
            },
            r#"{"type":"join","scope":"board","value":[1,2]}"#,
        );
        pins(
            Request::Update {
                scope: s(),
                counter: 4,
                value: json!([3, 4]),
            },
            r#"{"type":"update","scope":"board","counter":4,"value":[3,4]}"#,
        );
        for (kind, name) in [
            (Kind::Records, "records"),
            (Kind::Streams, "streams"),
            (Kind::Rooms, "rooms"),
        ] {
            pins(
                Request::Close { scope: s(), kind },
                &format!(r#"{{"type":"close","scope":"board","kind":"{name}"}}"#),
            );
        }
    }

    #[test]
    fn messages_round_trip_as_pinned_json() {
        let s = || "board".to_string();
        pins(
            Message::Welcome { user: "ann".into() },
            r#"{"type":"welcome","user":"ann"}"#,
        );
        pins(
            Message::Pushed {
                scope: s(),
                id: "w1".into(),
                outcome: Outcome::Applied { cursor: 4 },
            },
            r#"{"type":"pushed","scope":"board","id":"w1","outcome":{"applied":{"cursor":4}}}"#,
        );
        pins(
            Message::Pulled {
                scope: s(),
                cursor: 4,
                acks: vec![
                    ("w1".into(), Outcome::Applied { cursor: 4 }),
                    (
                        "w2".into(),
                        Outcome::Refused {
                            reason: "no".into(),
                        },
                    ),
                ],
                answers: vec![("".into(), vec![("title".into(), json!("A"))])],
            },
            r#"{"type":"pulled","scope":"board","cursor":4,"acks":[["w1",{"applied":{"cursor":4}}],["w2",{"refused":{"reason":"no"}}]],"answers":[["",[["title","A"]]]]}"#,
        );
        pins(
            Message::Watching { scope: s() },
            r#"{"type":"watching","scope":"board"}"#,
        );
        pins(
            Message::Hint {
                scope: s(),
                cursor: 5,
            },
            r#"{"type":"hint","scope":"board","cursor":5}"#,
        );
        pins(
            Message::Appended {
                scope: s(),
                op: "o1".into(),
                seq: 8,
            },
            r#"{"type":"appended","scope":"board","op":"o1","seq":8}"#,
        );
        pins(
            Message::Catchup {
                scope: s(),
                snapshot: Some(Snapshot {
                    seq: 6,
                    state: json!({"n": 6}),
                }),
                events: vec![Event {
                    seq: 7,
                    op: "o0".into(),
                    payload: json!(1),
                }],
                more: false,
            },
            r#"{"type":"catchup","scope":"board","snapshot":{"seq":6,"state":{"n":6}},"events":[{"seq":7,"op":"o0","payload":1}]}"#,
        );
        pins(
            Message::Catchup {
                scope: s(),
                snapshot: None,
                events: vec![],
                more: false,
            },
            r#"{"type":"catchup","scope":"board","snapshot":null,"events":[]}"#,
        );
        pins(
            Message::Catchup {
                scope: s(),
                snapshot: None,
                events: vec![Event {
                    seq: 1,
                    op: "o0".into(),
                    payload: json!(1),
                }],
                more: true,
            },
            r#"{"type":"catchup","scope":"board","snapshot":null,"events":[{"seq":1,"op":"o0","payload":1}],"more":true}"#,
        );
        pins(
            Message::Event {
                scope: s(),
                event: Event {
                    seq: 8,
                    op: "o1".into(),
                    payload: json!({"x": 1}),
                },
            },
            r#"{"type":"event","scope":"board","seq":8,"op":"o1","payload":{"x":1}}"#,
        );
        pins(
            Message::Joined {
                scope: s(),
                state: vec![("ann".into(), json!([1, 2]))],
            },
            r#"{"type":"joined","scope":"board","state":[["ann",[1,2]]]}"#,
        );
        pins(
            Message::Room {
                scope: s(),
                changed: vec![("ann".into(), json!([3, 4]))],
                left: vec!["bob".into()],
            },
            r#"{"type":"room","scope":"board","changed":[["ann",[3,4]]],"left":["bob"]}"#,
        );
        pins(
            Message::Revoked { scope: s() },
            r#"{"type":"revoked","scope":"board"}"#,
        );
        pins(
            Message::Closed {
                scope: s(),
                kind: Kind::Rooms,
            },
            r#"{"type":"closed","scope":"board","kind":"rooms"}"#,
        );
        pins(
            Message::Denied {
                scope: s(),
                reason: "not a member".into(),
            },
            r#"{"type":"denied","scope":"board","reason":"not a member"}"#,
        );
    }
}
