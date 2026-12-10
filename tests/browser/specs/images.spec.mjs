// Gate 6: the original diagrams render in the real client (and the text around them stays
// complete without them). Visits the three places that embed an image and asserts the <img>
// loaded with a non-zero natural size. AI-assisted (T160 Stage 2).
import { test, expect } from '@playwright/test'
import { GAME, level, step } from './helpers.mjs'

const places = [
  { name: 'Clock world introduction', url: `${GAME}/clock`, img: 'images/clock-13.svg' },
  { name: 'Lattice world introduction', url: `${GAME}/lattice`, img: 'images/box-13.svg' },
  { name: 'Triples level 3', url: level('Triples', 3), img: 'images/halves.svg' },
]

test('diagrams render in the client', async ({ page }) => {
  const errors = []
  page.on('pageerror', e => errors.push(String(e)))
  for (const p of places) {
    await step(`${p.name}: ${p.img} loads`, async () => {
      await page.goto(p.url)
      const img = page.locator(`img[src*="${p.img}"]`).first()
      await expect(img).toBeVisible({ timeout: 30_000 })
      await expect.poll(async () => img.evaluate(el => el.complete && el.naturalWidth > 0), { timeout: 30_000 }).toBe(true)
      const alt = await img.getAttribute('alt')
      expect((alt ?? '').length).toBeGreaterThan(20)
      const box = await img.boundingBox()
      expect(box?.width ?? 0).toBeGreaterThan(100)
      await img.scrollIntoViewIfNeeded()
      await page.screenshot({ path: `out/diagram-${p.img.split('/').pop().replace('.svg', '')}.png`, fullPage: false })
    })
  }
  expect(errors).toEqual([])
})
