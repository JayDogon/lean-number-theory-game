import { test, expect } from '@playwright/test'
import { GAME, level, submit, expectSolved, savedProgress, step } from './helpers.mjs'

// Run after the game container was restarted: the profile saved by ea.spec.mjs still has
// its progress, the solved proofs are shown again, and proof checking works after restart.
test.use({ storageState: 'out/ea-state.json' })

test('progress survives a server restart and a reload; the next level checks again', async ({ page }) => {
  await step('after server restart: saved profile still shows W1 1-6 and W2.1 solved', async () => {
    await page.goto(level('Divisors', 1))
    await expect(page.getByLabel('Level has once been solved successfully')).toBeVisible({ timeout: 240_000 }) // proof load
    await expect(page.getByText('exact ht').first()).toBeVisible()
    const p = await savedProgress(page)
    for (let i = 1; i <= 6; i++) expect(p.data.FirstSteps[i].completed).toBe(true)
    expect(p.data.Divisors[1].completed).toBe(true)
  })
  await step('reload keeps the check mark', async () => {
    await page.reload()
    await expect(page.getByLabel('Level has once been solved successfully')).toBeVisible({ timeout: 240_000 })
  })
  await step('W2.2 checks a fresh proof on the restarted server', async () => {
    await page.getByTitle('Next level').click()
    await expect(page).toHaveURL(new RegExp(`${GAME}/divisors/2$`))
    await submit(page, 'obtain ⟨t, ht⟩ := hab')
    await submit(page, 'obtain ⟨u, hu⟩ := hbc')
    await submit(page, 'rw [hu, ht]')
    await submit(page, 'exact ⟨t * u, Nat.mul_assoc a t u⟩')
    await expectSolved(page)
    const q = await savedProgress(page)
    expect(q.data.Divisors[2].completed).toBe(true)
  })
})
