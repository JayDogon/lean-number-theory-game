import { defineConfig } from '@playwright/test'

// The game runs through ./play.sh on the host; the tests reach it over the host network.
export default defineConfig({
  testDir: './specs',
  timeout: 900_000,
  expect: { timeout: 10_000 },   // proof loads pass their own long timeouts
  workers: 1,
  retries: 0,
  fullyParallel: false,
  reporter: [['list', { printSteps: true }], ['json', { outputFile: 'out/results.json' }]],
  outputDir: 'out/artifacts',
  use: {
    baseURL: process.env.NTGAME_URL ?? 'http://127.0.0.1:3001',
    browserName: 'chromium',
    headless: true,
    viewport: { width: 1400, height: 900 },
    screenshot: 'only-on-failure',
    trace: 'retain-on-failure',
  },
})
