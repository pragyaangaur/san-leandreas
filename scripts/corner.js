// Paste into the console of a fresh local ?hold page once the title is visible.
// Exercise browser input, tyre physics and the actual intersection together.
(() => {
  if (!location.search.includes("hold")) throw Error("Open the game with ?hold first");
  window.forceSize = [320, 200];
  const frame = count => stepGame(1 / 60, count);
  const key = (code, down) => dispatchEvent(new KeyboardEvent(down ? "keydown" : "keyup", {code}));
  const read = game.peek;
  function corner(shape, direction, startTurn) {
    const left = direction === "KeyA";
    const x = left ? 48 : 52;
    game.put(x, -146, 0, -0.1, 14);
    game.ride(shape);
    game.move(x, -146, 0);
    frame(10);
    key("KeyW", true);
    try {
      for (let i = 0; i < 240 && read(2) < startTurn; i++) frame(1);
      const entry = read(3);
      key(direction, true);
      let ticks = 0;
      while (ticks < 120 && Math.abs(read(23)) < 1.4) {
        frame(1);
        ticks++;
      }
      key(direction, false);
      frame(36);
      const angle = read(23) * (left ? 1 : -1) * 180 / Math.PI;
      const speed = read(3);
      const offset = read(2) + 100;
      const pass = angle >= 84 && angle <= 98 && Math.abs(offset) < 6 &&
        read(17) > 0.95 && read(10) === 100 && entry > 15 && speed >= entry * 0.9 &&
        ticks <= 90 && (read(0) - x) * (left ? 1 : -1) > 12;
      return {shape, direction, entry, speed, angle, offset, ticks, pass};
    } finally {
      key(direction, false);
      key("KeyW", false);
    }
  }
  try {
    press(13);
    stepGame(0.05, 35);
    const runs = [corner(1, "KeyA", -118), corner(1, "KeyD", -118), corner(0, "KeyD", -113)];
    console.table(runs);
    if (runs.some(r => !r.pass) || gl.getError()) throw Error("Full-throttle corner failed");
    return runs;
  } finally {
    delete window.forceSize;
  }
})()
