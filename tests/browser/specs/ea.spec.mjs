import { test, expect } from '@playwright/test'
import { GAME, level, input, submit, expectSolved, expectFailed, savedProgress, trackConsoleErrors, step, clickWorld, showProvedHere } from './helpers.mjs'

// Early-access packet (W1 + W2): a fresh browser profile solves all of World 1 through the
// real UI, which unlocks World 2; makes a mistake there and recovers; and saves its profile
// for the restart check in ea-resume.spec.mjs.
const W1 = [
  ['rfl'],
  ['exact h'],
  ['intro h', 'exact h'],
  ['apply f', 'exact h'],
  ['rw [h]', 'exact k'],
  ['exact ⟨k, h⟩'],
]

test.describe('early access: fresh player', () => {
  test('World 1 end to end, World 2 unlocked, error recovery in W2.1, profile saved', async ({ page, context }) => {
    const errors = []
    trackConsoleErrors(page, errors)
    await step('map: fresh profile, enter World 1 by clicking its node', async () => {
      await page.goto(GAME)
      await clickWorld(page, 'First steps')
      await expect(page).toHaveURL(new RegExp(`${GAME}/firststeps$`))
      await page.getByRole('link', { name: 'Start' }).first().click()
      await expect(page).toHaveURL(new RegExp(`${GAME}/firststeps/1$`))
    })
    for (let i = 0; i < W1.length; i++) {
      await step(`W1.${i + 1}: ${W1[i].join('; ')}`, async () => {
        await expect(page).toHaveURL(new RegExp(`${GAME}/firststeps/${i + 1}$`))
        for (const t of W1[i]) await submit(page, t)
        await expectSolved(page)
        const p = await savedProgress(page)
        expect(p.data.FirstSteps[i + 1].completed).toBe(true)
        expect(p.data.FirstSteps[i + 1].proof).toEqual(W1[i])
        if (i + 1 < W1.length) await page.getByTitle('Next level').click()
      })
    }
    await step('map: World 2 is unlocked after the World 1 boss and opens from its node', async () => {
      await page.goto(GAME)
      await expect(page.getByRole('link', { name: 'First steps', exact: true })).toBeVisible()
      await expect(page.getByRole('link', { name: 'The divisor workshop', exact: true })).toBeVisible()
      await clickWorld(page, 'The divisor workshop')
      await expect(page).toHaveURL(new RegExp(`${GAME}/divisors$`))
      await expect(page.getByText('unpacking witnesses').first()).toBeVisible()
      await page.getByRole('link', { name: 'Start' }).first().click()
      await expect(page).toHaveURL(new RegExp(`${GAME}/divisors/1$`))
    })
    await step('W2.1: goal shown, W1 cards in inventory, wrong move reported and repaired', async () => {
      await expect(page.getByText('∃ t, b = t * a').first()).toBeVisible({ timeout: 240_000 }) // proof load
      await showProvedHere(page)
      await expect(page.getByRole('button', { name: 'packDivisor', exact: true }).first()).toBeVisible()
      await submit(page, 'exact h')
      await expectFailed(page, /[Tt]ype mismatch|not defeq|mismatch/)
      const box = input(page)
      await expect(box).toHaveValue('exact h')
      await box.fill('obtain ⟨t, ht⟩ := h')
      await box.press('Enter')
      await expect(page.getByText('ht : b = a * t').first()).toBeVisible({ timeout: 240_000 })
      await submit(page, 'use t')
      await submit(page, 'rw [Nat.mul_comm]')
      await submit(page, 'exact ht')
      await expectSolved(page)
      const p = await savedProgress(page)
      expect(p.data.Divisors[1].completed).toBe(true)
      expect(p.data.FirstSteps[6].completed).toBe(true)
      expect(p.inventory).toContain('NTGame.packDivisor')
      await context.storageState({ path: 'out/ea-state.json' })
    })
    const critical = errors.filter(e => !/favicon|404|net::ERR_|ResizeObserver/.test(e))
    expect(critical, `console errors: ${critical.join('\n')}`).toEqual([])
  })
})
