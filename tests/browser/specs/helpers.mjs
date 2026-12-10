import { test, expect } from '@playwright/test'

export const GAME = '/g/local/lean-number-theory-game'
export const level = (world, n) => `${GAME}/${world.toLowerCase()}/${n}`

/** The typewriter input (aria-label = its placeholder) and its execute button */
export function input(page) {
  return page.locator('form textarea').first()
}
export async function submit(page, text) {
  const box = input(page)
  await expect(box).toBeEnabled({ timeout: 240_000 })
  await box.fill(text)
  await box.press('Enter')
}
/** The main goal text in the active goal view (text after the turnstile) */
export function goalView(page) {
  return page.locator('section[aria-label="Goal"], div:has(> svg)').last()
}
/** Collect browser console errors */
export function trackConsoleErrors(page, errors) {
  page.on('console', msg => { if (msg.type() === 'error') errors.push(msg.text()) })
  page.on('pageerror', err => errors.push(String(err)))
}
/** Wait until the proof check settled: either a completed banner or a failed step */
export async function expectSolved(page) {
  await expect(page.getByText('Level completed!')).toBeVisible({ timeout: 240_000 })
  await expect(page.getByLabel('Level has once been solved successfully')).toBeVisible()
}
export async function expectFailed(page, messageRe) {
  await expect(page.getByText('Failed command')).toBeVisible({ timeout: 240_000 })
  if (messageRe) await expect(page.locator('pre').filter({ hasText: messageRe }).first()).toBeVisible()
  await expect(page.getByLabel('Level has once been solved successfully')).toHaveCount(0)
}
/** The saved progress of this game in localStorage */
export async function savedProgress(page) {
  return page.evaluate(() => {
    const raw = localStorage.getItem('game_progress')
    if (!raw) return null
    return JSON.parse(raw).games['g/local/lean-number-theory-game'] ?? null
  })
}

/** A logged UI step (printed by the list reporter) */
export const step = (name, fn) => test.step(name, async () => { console.log(`[ui] ${name}`); return fn() })
/** Click a world on the SVG map: the link's box spans circle and label and its centre can sit
 *  over another node, so click the visible label text (Astra's trace, 2026-12-07). */
export async function clickWorld(page, name) {
  await page.getByRole('link', { name, exact: true }).locator('p').click({ timeout: 10_000 })
}

/** Open the inventory's Theorems tab and, when the tab is split into categories (several
 *  worlds present), show the "Proved here" category where earned statements are listed. */
export async function showProvedHere(page) {
  await page.getByRole('button', { name: 'Theorems', exact: true }).click()
  const cat = page.getByRole('button', { name: 'Proved here', exact: true })
  if (await cat.count()) await cat.first().click()
}
