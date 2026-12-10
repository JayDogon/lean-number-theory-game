import { test, expect } from '@playwright/test'
import { GAME, level, input, submit, expectSolved, expectFailed, savedProgress, trackConsoleErrors, showProvedHere } from './helpers.mjs'

// Milestone 1 slice: a fresh browser profile plays W1.1 and W1.2 through the real UI.
test.describe('slice: fresh player', () => {
  test('landing → game → world → level 1: rfl alone wins; level 2: wrong name, repair', async ({ page, context }) => {
    const errors = []
    trackConsoleErrors(page, errors)

    // landing page lists the local game
    await page.goto('/')
    await expect(page.getByRole('link', { name: /The prime atlas/ }).first()).toBeVisible()
    await page.goto(GAME)
    // the world map (an SVG with one link per world and level) renders with the intro text
    await expect(page.getByRole('link', { name: 'First steps' }).first()).toBeVisible()
    await expect(page.getByText('Nine worlds of number theory').first()).toBeVisible()

    // the world page, then its Start control
    await page.goto(`${GAME}/firststeps`)
    await expect(page.getByText('A proof in this game is a short list of').first()).toBeVisible()
    await page.getByRole('link', { name: 'Start' }).first().click()
    await expect(page).toHaveURL(new RegExp(`${GAME}/firststeps/1$`))

    // W1.1: the initial state shows the context and the goal before anything is typed
    await expect(page.getByText('n = n').first()).toBeVisible({ timeout: 240_000 }) // first proof-server load
    await expect(page.getByText('Type `rfl`', { exact: false }).or(page.getByText('Type rfl', { exact: false })).first()).toBeVisible()
    const before1 = await savedProgress(page)
    expect(before1?.data?.FirstSteps?.[1]?.completed ?? false).toBe(false)
    await submit(page, 'rfl')
    await expectSolved(page)
    const after1 = await savedProgress(page)
    expect(after1.data.FirstSteps[1].completed).toBe(true)
    expect(after1.data.FirstSteps[1].proof).toEqual(['rfl'])
    expect(after1.difficulty).toBe(2)

    // Next level becomes available only after completion
    await page.getByTitle('Next level').click()
    await expect(page).toHaveURL(new RegExp(`${GAME}/firststeps/2$`))
    // W1.2: the earned card is listed in the inventory's Theorems tab ("Proved here" category)
    await showProvedHere(page)
    await expect(page.getByRole('button', { name: 'firstReflection', exact: true }).first()).toBeVisible({ timeout: 30_000 })
    await submit(page, 'exact n')
    await expectFailed(page, /[Uu]nknown identifier .n./)
    // the goal is still displayed (nothing lost)
    await expect(page.getByText('a = b').first()).toBeVisible()
    // repair: the failed step's text is in the input to edit
    const box = input(page)
    await expect(box).toHaveValue('exact n')
    await box.fill('exact h')
    await box.press('Enter')
    await expectSolved(page)
    const after2 = await savedProgress(page)
    expect(after2.data.FirstSteps[2].completed).toBe(true)
    expect(after2.data.FirstSteps[2].proof).toEqual(['exact h'])
    expect(after2.inventory).toContain('NTGame.firstReflection')

    // reload keeps the proof and the check mark
    await page.reload()
    await expect(page.getByLabel('Level has once been solved successfully')).toBeVisible({ timeout: 240_000 })
    await expect(page.getByText('exact h').first()).toBeVisible()
    await context.storageState({ path: 'out/profile-after-slice.json' })

    const critical = errors.filter(e => !/favicon|404|net::ERR_|ResizeObserver/.test(e))
    expect(critical, `console errors: ${critical.join('\n')}`).toEqual([])
  })

  test('a different clean profile starts at the beginning', async ({ page }) => {
    await page.goto(level('FirstSteps', 1))
    const progress = await savedProgress(page)
    expect(progress?.data?.FirstSteps?.[1]?.completed ?? false).toBe(false)
    await expect(page.getByLabel('Level has once been solved successfully')).toHaveCount(0)
    // level 2 is reachable by URL but the Next control on level 1 is disabled until solved
    await expect(page.getByTitle('Next level')).toBeDisabled()
  })
})
