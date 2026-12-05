export interface Pend {
  id: number;
  sent: boolean;
}

export type Offer = "apply" | "ignore" | "gap";

export declare class StreamReader {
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
  StreamReader: typeof StreamReader;
}

export function load(
  source?: string | URL | Response | Promise<Response> | BufferSource,
): Promise<Kernel>;
