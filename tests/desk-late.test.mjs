// lib/desklate.ts: the age past which the desk and the MCP hold steps and split problems back. 5 minutes unless the Worker
// variable DESK_LIST_LATE_MINUTES gives a whole number of minutes from 5 to 720; any other value is 5 minutes.
import assert from "node:assert/strict";
import { test } from "node:test";
import { lateMs, tooLate } from "../lib/desklate.ts";

const withVar = (value, run) => {
  const had = Object.hasOwn(process.env, "DESK_LIST_LATE_MINUTES"), old = process.env.DESK_LIST_LATE_MINUTES;
  if (value === undefined) delete process.env.DESK_LIST_LATE_MINUTES; else process.env.DESK_LIST_LATE_MINUTES = value;
  try { return run(); } finally { if (had) process.env.DESK_LIST_LATE_MINUTES = old; else delete process.env.DESK_LIST_LATE_MINUTES; }
};

test("no variable: 5 minutes, as lib/deskclosed.ts LATE_MS", () => {
  withVar(undefined, () => assert.equal(lateMs(), 300_000));
});

test("a whole number of minutes from 5 to 720 is taken; anything else is 5 minutes", () => {
  for (const [value, minutes] of [["5", 5], ["6", 6], ["480", 480], ["720", 720]]) withVar(value, () => assert.equal(lateMs(), minutes * 60_000, value));
  for (const value of ["", "0", "4", "721", "1000", "9999", "-480", "+480", "480 ", " 480", "480.0", "4e2", "0480", "abc", "NaN", "Infinity", "480m", "٤٨٠"])
    withVar(value, () => assert.equal(lateMs(), 300_000, JSON.stringify(value)));
});

test("tooLate: nothing is not late; a time is late from the limit on; a date that cannot be read is late", () => {
  withVar(undefined, () => {
    const now = Date.now();
    for (const none of [null, undefined, false, 0, ""]) assert.equal(tooLate(none), false, String(none));
    assert.equal(tooLate(now - 200_000), false);
    assert.equal(tooLate(now - 400_000), true);
    assert.equal(tooLate(new Date(now - 200_000).toISOString()), false);
    assert.equal(tooLate(new Date(now - 400_000).toISOString()), true);
    for (const odd of ["yesterday", NaN, {}, [], true]) assert.equal(tooLate(odd), true, String(odd));
  });
  withVar("480", () => {
    const now = Date.now();
    assert.equal(tooLate(now - 350 * 60_000), false);
    assert.equal(tooLate(new Date(now - 479 * 60_000).toISOString()), false);
    assert.equal(tooLate(now - 481 * 60_000), true);
    assert.equal(tooLate(new Date(now - 47 * 3_600_000).toISOString()), true);
  });
});
