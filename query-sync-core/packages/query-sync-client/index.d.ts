export interface Pend {
  id: number;
  sent: boolean;
}

export type Offer = "apply" | "ignore" | "gap";

export interface StreamReader {
  last: bigint;
  offer(seq: bigint): Offer;
  load(seq: bigint): void;
}

export function includeAcked(answers: number[][], acked: number[]): number[][];

export interface Kernel {
  receive(done: number[], pending: number[], applied: number[]): { pending: number[]; applied: number[] };
  prune(applied: number[], incs: number[][]): { needed: number[]; keep: boolean[] };
  under(mp: number[], ma: number[], lp: number[], la: number[]): { pending: number[]; applied: number[] };
  leaving(wp: number[], wa: number[], lp: number[], la: number[], refused: boolean): number[];
  answered(applied: number[], pending: Pend[]): number[];
  lays(inc: number[], applied: number[], pending: Pend[]): number[];
  cursorOf(stored: number, had: number | null): number;
  newer(a: number | null, o: number | null): boolean;
  StreamReader: new () => StreamReader;
}

export function load(
  source?: string | URL | Response | Promise<Response> | BufferSource,
): Promise<Kernel>;

export type Json = unknown;
export type Change = [key: string, value: Json | null];
export interface Write {
  id: string;
  changes: Change[];
}
export interface SocketLike {
  send(data: string): void;
  close(): void;
  onopen: (() => void) | null;
  onmessage: ((event: { data: string }) => void) | null;
  onclose: (() => void) | null;
}

export class Connection {
  constructor(options: {
    url: string;
    token: string;
    socket?: (url: string) => SocketLike;
    maxBackoff?: number;
    backoff?: (attempt: number) => number;
    onStatus?: (up: boolean) => void;
  });
  user: string | null;
  up: boolean;
  open(): void;
  close(): void;
}

export interface RecordsState {
  outbox: Write[];
  applied: Write[];
  cursor: number;
  answers: Record<string, { rows: [string, Json][]; included: string[] }>;
}

export class RecordsClient {
  constructor(
    connection: Connection,
    options: {
      kernel: Kernel;
      scope: string;
      queries?: string[];
      state?: Partial<RecordsState>;
      newId?: () => string;
      onChange?: (state: RecordsState) => void;
      onRefused?: (refused: { id: string; changes: Change[]; reason: string }) => void;
      onDenied?: (message: { type: string; scope: string; reason?: string }) => void;
    },
  );
  push(changes: Change[]): string;
  settled(id: string): Promise<{ applied: true } | { refused: { reason: string } }>;
  addQuery(query: string): void;
  view(query: string): { rows: [string, Json][]; writes: Write[] };
  state(): RecordsState;
  close(): void;
}

export interface StreamEvent {
  seq: number;
  op: string;
  payload: Json;
}

export class StreamClient {
  constructor(
    connection: Connection,
    options: {
      kernel: Kernel;
      scope: string;
      last?: number | bigint;
      newId?: () => string;
      onEvent?: (event: StreamEvent) => void;
      onSnapshot?: (snapshot: { seq: number; state: Json }) => void;
      onDenied?: (message: { type: string; scope: string; reason?: string }) => void;
    },
  );
  readonly last: bigint;
  append(payload: Json, op?: string): Promise<number>;
  close(): void;
}

export class RoomClient {
  constructor(
    connection: Connection,
    options: {
      scope: string;
      value: Json;
      onChange?: (participants: Map<string, Json>) => void;
      onEnded?: (ended: { type: string; reason?: string }) => void;
    },
  );
  readonly participants: Map<string, Json>;
  update(value: Json): void;
  close(): void;
}
