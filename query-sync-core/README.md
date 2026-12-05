# Query sync, durable streams, and live rooms

An MIT-licensed Rust kernel for reconciling queued writes and choosing which writes to lay over cached query answers. The crate has no dependencies and does no I/O. **Browser persistence, room protocols, and media transport are not part of this crate.**

## Use the Rust kernel

```sh
cargo add query-sync-core --git https://github.com/jgetzel/jgetzel-skills
```

Pin a Git revision for reproducible builds. The crate is not on crates.io.

```rust
use query_sync_core::{lays, receive, Pend};

// Query answer predates write 7, so draw its optimistic patch.
assert_eq!(lays(&vec![], &vec![], &vec![Pend { id: 7, sent: false }]), vec![7]);

// A pull acknowledges write 7 and returns an answer that includes it.
let (pending, applied) = receive(&vec![7], &vec![7], &vec![]);
assert!(pending.is_empty());
assert!(lays(&vec![7], &applied, &vec![]).is_empty());
```

The caller owns write payloads, the order of the lists it passes in, and which writes a cached answer already includes. Map ordered IDs to `u32` consistently across all lists in a call; don't truncate UUIDs. The crate returns IDs to patch, not patched query bodies.

## Pick the guarantee before the transport

| Channel | What a client asks for | What survives a restart | Examples |
| --- | --- | --- | --- |
| Durable records | “What is true now?” Pull query answers as of a cursor. | Committed records and whatever audit history the app keeps. | Space layout, membership, permissions. |
| Durable ordered stream | “What happened after sequence N?” Catch up on committed events in scope order, or load a snapshot and its tail if old events were compacted. | Committed events or a checkpoint that subsumes them. | A replayable shared-board edit feed, a retained chat timeline. |
| Ephemeral room state | “What is true right now while we’re here?” Receive current values and newer updates, not a backlog. | Nothing required. Rejoining clients publish fresh values. | Online presence, avatar position, typing. |
| Live media | “What can I play now?” Deliver packets in time for playout; recover from loss within the latency budget. | Nothing required for the call. Recording, if offered, is a separate product feature. | Microphone audio, camera video, screen share. |

**Both records and durable streams can be stored in Postgres.** The difference is what the client consumes: an answer that may skip intermediate states, or an ordered history that a live reader can resume. An event can be obsolete in a record’s current state and still matter to a stream reader. Ephemeral updates, by contrast, can be superseded or dropped without catch-up. Reliable transport alone does not make data durable: a WebSocket can carry both a durable event and a replaceable presence update.

### An internal changelog is not a client event feed

A records server can write current rows and append row changes to an internal changelog. A pull can use that log to find which answers might have changed and to attach a cursor. The browser gets answers, not log entries. If a title changes from A to B to C between pulls, the browser can go straight from A to C. A durable stream reader would receive both edits in order when catching up within the retained history. The raw changelog is also row-level, not a list of user actions: one action can touch several rows. Don’t expose it as a public operation feed by default; define the events consumers actually need.

## Integrate the kernel for records

The caller owns the durable outbox, answer cache, cross-tab coordination, retry loop, and subscriptions. The app supplies query identity, write payloads and transport, and the patch that applies a pending write to a query answer. The kernel reconciles the ordered write IDs; it does not send requests or store any data.

The records server needs to deduplicate a write ID in the same transaction that applies the write, and return the pull cursor, acknowledgements, and query answers from the same database snapshot. Commit order must be safe for the cursor: an older change must not become visible after a pull has already advanced past it. A notification is only a hint to pull, never the payload or the source of truth.

A shared space needs a shared authorization and ordering scope. Either fan out invalidation to each authorized reader or design the pull with a cursor per shared scope; a per-user cursor alone won’t make another user’s layout update visible. Test changes across two users, not just two tabs of one user.

## Add a durable stream only where order is part of the feature

Start with records if all users need is the current space layout. Add a durable stream if consumers need intermediate operations, replay, or a resumable timeline. For a shared whiteboard, for example, use records for the board’s title and permissions, a durable stream for operations if replay is required, and ephemeral state for live pointers. A protocol can use one transaction to update records and append a domain event when both need to reflect the same change.

A small server-ordered stream can start in Postgres:

1. Pick an ordering scope (a board, channel, or space), not a global order. Give each operation a stable client-generated ID for retries and each committed event a sequence within its scope.
2. Serialize appends per scope. Commit the event and its deduplication record together before acknowledging the sender or broadcasting to readers. A room can batch writes or cache the tail later; its memory must not be the sole copy of an acknowledged event.
3. Reconnect with the last applied sequence. Fetch the missing tail, or an authorized snapshot at a specific sequence and the tail after it when history has been compacted. A missed live notification cannot make a committed event disappear. Retain deduplication state for the retry window even if old events are compacted.
4. Define conflicts separately from delivery. A server-ordered command stream is enough for many features. Concurrent offline text editing may warrant a CRDT or OT; the log and its sequence alone do not merge edits. A list CRDT can handle plain text; Yjs/yrs is an option when rich-text tooling matters. Neither is a prerequisite for a live room.

Check the boundaries with tests: a retry after a lost ack doesn’t append twice, a restart preserves acknowledged events, a reconnect misses nothing, and snapshot plus tail yields the same state as replay. Test revocation against both the live subscription and the catch-up path.

## Live rooms for a spatial meeting app

**Presence and movement.** Authorize room joins against durable membership. Keep the latest position or presence per participant/session in memory, coalesce updates for slow readers, and expire participants on disconnect or timeout. Include a session identity and a monotonic update counter so an old update can’t overwrite a new one. Send current state on join or reconnect, not the path someone walked while the viewer was gone. A WebSocket is a reasonable starting point; coalesce before sending rather than building an unbounded queue. If movement needs collision or game rules, decide what the server validates separately from how positions are relayed.

**Audio and video.** Use a separate WebRTC media plane with an SFU (selective forwarding unit), not the query pull, the durable event log, or the presence socket. The app can use positions and room policy to choose subscriptions; the SFU forwards the chosen tracks and layers. Put a cap on audible/visible neighbors even in a crowded room, and use a separate stage/broadcast mode if everyone should hear or see a few presenters. Derive and enforce room access in media authorization too; client-side proximity is not a security boundary. Plan for TURN for restrictive networks. Start by evaluating an existing SFU rather than building a media relay into the sync library.

**Size by subscriptions, not just headcount.** At 150 participants, everyone receiving everyone else means 22,350 directed subscriptions *per track type*, before considering bitrate or retransmits. An SFU avoids having each publisher upload separately to everyone, but it doesn’t remove the cost of forwarding to everyone. A cap of eight incoming video publishers per participant puts that part at up to 1,200 subscriptions; that’s a sizing example, not a capacity claim. Load-test crowded proximity groups and all-hands mode, not just evenly spaced avatars. Measure SFU bandwidth, client receive and decode load, time to first media, and behavior on loss, reconnect, and TURN.

A practical first cut is **query sync for persistent space state, ephemeral room state for movement and presence, and WebRTC/SFU for media**. Add the durable event API when a concrete feature calls for replay. The channels can share identity and authorization without sharing a queue, an acknowledgement policy, or a storage model.
