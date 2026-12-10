import { test, expect } from '@playwright/test'
import { GAME, level, submit, expectSolved, savedProgress, step, clickWorld, showProvedHere } from './helpers.mjs'

// Append-only upgrade: the profile saved on the OLD release (ea.spec.mjs: W1.1-1.6 and W2.1
// solved) is loaded against the NEW release on the same origin and game ID. Everything earned
// must survive and the new worlds must appear on the map.
test.use({ storageState: 'out/ea-state.json' })

test('saved r1 profile on the new release: proofs, map state, earned cards, same game ID; next level still checks', async ({ page }) => {
  const newWorlds = (process.env.NTGAME_NEW_WORLDS ?? '').split('|').filter(Boolean)
  await step('same game ID and saved progress intact', async () => {
    await page.goto(level('Divisors', 1))
    await expect(page).toHaveURL(new RegExp(`${GAME}/divisors/1$`))
    const p = await savedProgress(page)
    expect(p).not.toBeNull()
    for (let i = 1; i <= 6; i++) expect(p.data.FirstSteps[i].completed).toBe(true)
    expect(p.data.Divisors[1].completed).toBe(true)
    expect(p.data.Divisors[1].proof).toEqual(['obtain ⟨t, ht⟩ := h', 'use t', 'rw [Nat.mul_comm]', 'exact ht'])
    expect(p.data.FirstSteps[6].proof).toEqual(['exact ⟨k, h⟩'])
    expect(p.inventory).toContain('NTGame.packDivisor')
  })
  await step('proof text restored and check mark shown on the new release', async () => {
    await expect(page.getByLabel('Level has once been solved successfully')).toBeVisible({ timeout: 240_000 }) // proof load
    await expect(page.getByText('exact ht').first()).toBeVisible()
    await showProvedHere(page)
    await expect(page.getByRole('button', { name: 'packDivisor', exact: true }).first()).toBeVisible()
  })
  await step('map: World 1 and 2 as before, new worlds present', async () => {
    await page.goto(GAME)
    await expect(page.getByRole('link', { name: 'First steps', exact: true })).toBeVisible()
    await expect(page.getByRole('link', { name: 'The divisor workshop', exact: true })).toBeVisible()
    for (const w of newWorlds) await expect(page.getByRole('link', { name: w, exact: true })).toBeVisible()
    await clickWorld(page, 'The divisor workshop')
    // a world with saved progress opens at its first unsolved level (/divisors/2 here), a fresh one at its intro
    await expect(page).toHaveURL(new RegExp(`${GAME}/divisors(/\\d+)?$`))
  })
  await step('W2.2 checks a fresh proof on the new release', async () => {
    await page.goto(level('Divisors', 2))
    await submit(page, 'obtain ⟨t, ht⟩ := hab')
    await submit(page, 'obtain ⟨u, hu⟩ := hbc')
    await submit(page, 'rw [hu, ht]')
    await submit(page, 'exact ⟨t * u, Nat.mul_assoc a t u⟩')
    await expectSolved(page)
    const q = await savedProgress(page)
    expect(q.data.Divisors[2].completed).toBe(true)
    expect(q.data.Divisors[1].completed).toBe(true)
  })
})
