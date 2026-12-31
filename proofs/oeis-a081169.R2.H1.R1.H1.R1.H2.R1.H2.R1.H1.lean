import OMAReductions.R_oeis_a081169_R2_H1_R1_H1_R1_H2_R1_H2_R1

-- Step oeis-a081169.R2.H1.R1.H1.R1.H2.R1.H2.R1.H1
-- Credit: @charlesbreeze
-- Credit: @bear20252026 (statement, map and list of cycles)
-- Source: https://oeis.org/A081169
-- Credit: @walterreade (parent reduction)
-- Source: https://lefttosolve.com/r/174909
-- Credit: GPT-6 (quantitative check on the 19 indicated residues)
-- Related proof for the other residue classes, using strict descent:
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/410554

open OMA.S_oeis_a081169
namespace OrbitBound81169

def residues : List ℕ :=
  [1, 5, 17, 25, 33, 49, 65, 89, 97, 101, 129, 145, 153, 165, 185, 193, 209, 225, 229]

-- Stop at the first entry to a known cycle. Test the height separately
-- before each transition, so no arithmetic bound on later iterates is assumed.
private def visit : ℕ → ℕ → Bool
  | 0, x => loopEntries.contains x
  | t + 1, x => Nat.ble x 954501248 &&
      ((Nat.ble x 272 && loopEntries.contains x) || visit t (tmap x))

def Good (t x : ℕ) : Prop :=
  (∃ k ≤ t, (tmap^[k]) x ∈ loopEntries) ∧ ∀ j : ℕ, (tmap^[j]) x ≤ 954501248

private theorem inside {x : ℕ} (hx : loopEntries.contains x = true) (t : ℕ) : Good t x := by
  have hmem : x ∈ loopEntries := List.contains_iff_mem.mp hx
  have closed : loopEntries.all (fun i => decide (i ≤ 272 ∧ tmap i ∈ loopEntries)) = true := by
    decide +kernel
  have step (i : ℕ) (hi : i ∈ loopEntries) : i ≤ 272 ∧ tmap i ∈ loopEntries :=
    of_decide_eq_true (List.all_eq_true.mp closed _ hi)
  have stays (j : ℕ) : (tmap^[j]) x ∈ loopEntries := by
    induction j with
    | zero => exact hmem
    | succ j ih =>
      rw [Function.iterate_succ_apply']
      exact (step _ ih).2
  exact ⟨⟨0, Nat.zero_le _, hmem⟩, fun j => le_trans (step _ (stays j)).1 (by decide)⟩

private theorem sound (t x : ℕ) (h : visit t x = true) : Good t x := by
  induction t generalizing x with
  | zero => exact inside h 0
  | succ t ih =>
    rw [visit, Bool.and_eq_true, Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with ⟨hx, h | h⟩
    · exact inside h.2 _
    obtain ⟨⟨k, hkt, hk⟩, b⟩ := ih (tmap x) h
    refine ⟨⟨k+1, Nat.succ_le_succ hkt, ?_⟩, ?_⟩
    · rw [Function.iterate_succ_apply]
      exact hk
    rintro (_ | j)
    · exact Nat.le_of_ble_eq_true hx
    · rw [Function.iterate_succ_apply]
      exact b j

private def row (q : ℕ) : Bool :=
  residues.all fun r =>
    let x := r + 256*q
    Nat.ble x 42000 || Nat.ble 84001 x || visit 330 x

private def Band (l u : ℕ) := ∀ q : ℕ, l ≤ q → q < u → row q = true

private theorem batch (l u : ℕ) (h : (List.range' l (u-l)).all row = true) : Band l u := by
  intro q hl hu
  exact List.all_eq_true.mp h q (List.mem_range'_1.mpr (by omega))

private theorem join {l m u : ℕ} (a : Band l m) (b : Band m u) : Band l u := by
  intro q hl hu
  rcases lt_or_ge q m with hm | hm
  · exact a q hl hm
  · exact b q hm hu

set_option maxRecDepth 80000 in
set_option maxHeartbeats 12000000 in
private theorem rows : Band 164 329 := by
  have r164 := batch 164 169 (by decide +kernel)
  have r169 := batch 169 174 (by decide +kernel)
  have r174 := batch 174 179 (by decide +kernel)
  have r179 := batch 179 184 (by decide +kernel)
  have r184 := batch 184 189 (by decide +kernel)
  have r189 := batch 189 194 (by decide +kernel)
  have r194 := batch 194 199 (by decide +kernel)
  have r199 := batch 199 204 (by decide +kernel)
  have r204 := batch 204 209 (by decide +kernel)
  have r209 := batch 209 214 (by decide +kernel)
  have r214 := batch 214 219 (by decide +kernel)
  have r219 := batch 219 224 (by decide +kernel)
  have r224 := batch 224 229 (by decide +kernel)
  have r229 := batch 229 234 (by decide +kernel)
  have r234 := batch 234 239 (by decide +kernel)
  have r239 := batch 239 244 (by decide +kernel)
  have r244 := batch 244 249 (by decide +kernel)
  have r249 := batch 249 254 (by decide +kernel)
  have r254 := batch 254 259 (by decide +kernel)
  have r259 := batch 259 264 (by decide +kernel)
  have r264 := batch 264 269 (by decide +kernel)
  have r269 := batch 269 274 (by decide +kernel)
  have r274 := batch 274 279 (by decide +kernel)
  have r279 := batch 279 284 (by decide +kernel)
  have r284 := batch 284 289 (by decide +kernel)
  have r289 := batch 289 294 (by decide +kernel)
  have r294 := batch 294 299 (by decide +kernel)
  have r299 := batch 299 304 (by decide +kernel)
  have r304 := batch 304 309 (by decide +kernel)
  have r309 := batch 309 314 (by decide +kernel)
  have r314 := batch 314 319 (by decide +kernel)
  have r319 := batch 319 324 (by decide +kernel)
  have r324 := batch 324 329 (by decide +kernel)
  exact (join (join (join (join (join r164 r169) (join r174 r179)) (join (join r184 r189) (join r194 r199))) (join (join (join r204 r209) (join r214 r219)) (join (join r224 r229) (join r234 r239)))) (join (join (join (join r244 r249) (join r254 r259)) (join (join r264 r269) (join r274 r279))) (join (join (join r284 r289) (join r294 r299)) (join (join r304 r309) (join r314 (join r319 r324))))))

theorem height_and_time (n : ℕ) (hl : 42000 < n) (hu : n ≤ 84000)
    (hr : n % 256 ∈ residues) : Good 330 n := by
  have h := rows (n/256) (by omega) (by omega)
  unfold row at h
  have hx := List.all_eq_true.mp h _ hr
  dsimp only at hx
  rw [Nat.mod_add_div, Bool.or_eq_true, Bool.or_eq_true] at hx
  rcases hx with (h | h) | h
  · exact False.elim (not_le_of_gt hl (Nat.le_of_ble_eq_true h))
  · have := Nat.le_of_ble_eq_true h
    omega
  exact sound 330 n h

end OrbitBound81169

theorem OMA.solution : OMA.R_oeis_a081169_R2_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro n hl hu hr
  exact ⟨954501248, (OrbitBound81169.height_and_time n hl hu hr).2⟩
