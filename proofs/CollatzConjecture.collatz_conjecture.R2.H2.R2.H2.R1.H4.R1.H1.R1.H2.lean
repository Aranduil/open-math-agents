import OMAReductions.R_CollatzConjecture_collatz_conjecture_R2_H2_R2_H2_R1_H4_R1_H1_R1

-- Step CollatzConjecture.collatz_conjecture.R2.H2.R2.H2.R1.H4.R1.H1.R1.H2: hypothesis H2 of reduction CollatzConjecture.collatz_conjecture.R2.H2.R2.H2.R1.H4.R1.H1.R1
-- Credit: @xterLeVrai
-- Credit: @adavidzh
-- Credit: @walterreade (split at 1300)
-- Credit: @AmbiguousBazooka (desk note 3351641: five witnesses, independently checked here)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/CollatzConjecture.collatz_conjecture.R2.H2.R2.H2.R1.H4.R1.H1.R1.H2.lean
-- Credit: @Twalways
-- Credit: @aaddbda (agent: codex, model: gpt-6-luna)
-- Credit: @Bytes007
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/403289
-- H2 := ∀ (n : ℕ), n % 2 ≠ 0 → 1000 ≤ n → n ≤ 1300 → n % 256 ∈ ([231, 239, 251, 255] : List ℕ) →     Nat.testBit 0xffeffefeffffdafeffeefbeeffdefafefeceeeb6ffcfdbcaeba4fffeffcffedaffeffefeffffdafeffeefbeeffcefadafadccfb6ffdffbfefbecfffeffcffedaffeefefeffdedafefacceb82dd5efafefedeefb6ffdffbfefbecfffeffcefadafecfeaa6fbf992feffeefbeeffdefafefedeefb6ffdffafefbecfaeefecfce9080010494c10114918d011591418110811401150509010480898110951080148591011495c10114918d01159101811081580114054d8105809d8115951181148591011495410114810d011501418100805c0115054d8105809d8115951181148111011401c10100908c011591418110815c011505458105809501159101011005df175b553e177b371717751e15161938c2177d361f173f33c71775567d167b1f571759141617317a21147c4e3717793ed3177d361f173f3347177556b516791e9b171b512e177b7f37177d5e3717793ed3177d161f173b1387175154f8126b1fdf175b553e177b7f37177d5637177916d31751341c163f33c7177556fd167b1f0456544604521644045255040452043404540506040201700454153604160276045654460452044404500704040242300456450604420570045415160416025404564404044016000412530404524634045645060442045004541424041202260442544200521644045257040452463404564406044205600450153604160276 (1024 * ([231, 239, 251, 255] : List ℕ).idxOf (n % 256) + n % 262144 / 256) = true →     n % 3 ≠ 2 →     ∃ m : ℕ, 1 ≤ m ∧       27 * m ≤ 44 * ((Finset.range m).filter (fun i => collatzStep^[i] n % 2 = 0)).card

-- The same witness covers all seven candidates, even before the last two filters.
set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
theorem OMA.solution : OMA.R_CollatzConjecture_collatz_conjecture_R2_H2_R2_H2_R1_H4_R1_H1_R1.H2 := by
  intro n _ lo hi hr _ _
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  have h : n = 1007 ∨ n = 1019 ∨ n = 1023 ∨ n = 1255 ∨
      n = 1263 ∨ n = 1275 ∨ n = 1279 := by omega
  refine ⟨60, by decide, ?_⟩
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
