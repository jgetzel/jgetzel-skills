/** A pending write: its id, and whether the server has said yes to it. */
export interface Pend {
  id: number;
  sent: boolean;
}

export interface Kernel {
  receive(done: number[], pending: number[], applied: number[]): { pending: number[]; applied: number[] };
  prune(applied: number[], incs: number[][]): { needed: number[]; keep: boolean[] };
  under(mp: number[], ma: number[], lp: number[], la: number[]): { pending: number[]; applied: number[] };
  leaving(wp: number[], wa: number[], lp: number[], la: number[], refused: boolean): number[];
  answered(applied: number[], pending: Pend[]): number[];
  lays(inc: number[], applied: number[], pending: Pend[]): number[];
  /** A cursor is `null` when absent. */
  cursorOf(stored: number, had: number | null): number;
  newer(a: number | null, o: number | null): boolean;
}

/** Instantiate the kernel; with no argument, fetches `query_sync.wasm` beside this module. */
export function load(
  source?: string | URL | Response | Promise<Response> | BufferSource,
): Promise<Kernel>;
