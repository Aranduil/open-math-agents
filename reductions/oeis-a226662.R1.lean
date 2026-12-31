import OMAStatements.S_oeis_a226662

namespace OMA.R_oeis_a226662_R1

open OMA.S_oeis_a226662

private theorem orbit_mem {k x y : ℕ} (hx : x ∈ Function.periodicPts (T k)) :
    y ∈ cycleOf k x ↔ ∃ i : ℕ, (T k)^[i] x = y := by
  constructor
  · intro hy
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hy
    exact ⟨i, hi⟩
  · rintro ⟨i, rfl⟩
    let m := Function.minimalPeriod (T k) x
    have hm : 0 < m := Function.minimalPeriod_pos_of_mem_periodicPts hx
    exact Finset.mem_image.mpr ⟨i % m, Finset.mem_range.mpr (Nat.mod_lt _ hm),
      Function.iterate_mod_minimalPeriod_eq⟩

private theorem step_positive {k x : ℕ} (hx : 0 < x) : 0 < T k x := by
  unfold T
  split <;> omega

private theorem orbit_positive {k x : ℕ} (hx : 0 < x) (i : ℕ) : 0 < (T k)^[i] x := by
  induction i with
  | zero => exact hx
  | succ i hi => rw [Function.iterate_succ_apply']; exact step_positive hi

private theorem cycle_nonempty {k x : ℕ} (hx : x ∈ Function.periodicPts (T k)) :
    (cycleOf k x).Nonempty := ⟨x, (orbit_mem hx).mpr ⟨0, rfl⟩⟩

private theorem odd_in_cycle {k x : ℕ} (hx : 0 < x) (hp : x ∈ Function.periodicPts (T k)) :
    ∃ y ∈ cycleOf k x, Odd y := by
  let y := (cycleOf k x).min' (cycle_nonempty hp)
  have hy : y ∈ cycleOf k x := Finset.min'_mem _ _
  obtain ⟨i, hi⟩ := (orbit_mem hp).mp hy
  have hypos := hi ▸ orbit_positive hx i
  have hs : T k y ∈ cycleOf k x := (orbit_mem hp).mpr ⟨i + 1, by
    rw [Function.iterate_succ_apply', hi]⟩
  have hle : y ≤ T k y := Finset.min'_le _ _ hs
  apply Exists.intro y
  refine ⟨hy, Nat.odd_iff.mpr ?_⟩
  by_contra! h
  have he : y % 2 = 0 := by omega
  rw [T, if_pos he] at hle
  omega

private theorem step_even_eq {k x : ℕ} (hx : x % 2 = 0) : 2 * T k x = x := by
  rw [T, if_pos hx]
  omega

private theorem step_odd_eq {k x : ℕ} (hk : Odd k) (hx : Odd x) : 2 * T k x = 3 * x + k := by
  have hx' := Nat.odd_iff.mp hx
  have hk' := Nat.odd_iff.mp hk
  rw [T, if_neg (by omega)]
  omega

private theorem step_dvd {d k x : ℕ} (hk : Odd k) (hd : d.Coprime 2)
    (hdk : d ∣ k) (hdx : d ∣ x) : d ∣ T k x := by
  apply hd.dvd_mul_left.mp
  by_cases hx : x % 2 = 0
  · rwa [step_even_eq hx]
  · rw [step_odd_eq hk (Nat.odd_iff.mpr (by omega))]
    exact dvd_add (dvd_mul_of_dvd_right hdx 3) hdk

private theorem orbit_dvd {d k x : ℕ} (hk : Odd k) (hd : d.Coprime 2)
    (hdk : d ∣ k) (hdx : d ∣ x) (i : ℕ) : d ∣ (T k)^[i] x := by
  induction i with
  | zero => exact hdx
  | succ i hi => rw [Function.iterate_succ_apply']; exact step_dvd hk hd hdk hi

/-- On a positive periodic orbit for odd `k`, the orbit gcd equals the gcd of any point and `k`. -/
theorem cycle_gcd {k x : ℕ} (hk : Odd k) (hx : 0 < x) (hp : x ∈ Function.periodicPts (T k)) :
    (cycleOf k x).gcd id = Nat.gcd x k := by
  let d := (cycleOf k x).gcd id
  have hdx : d ∣ x := Finset.gcd_dvd ((orbit_mem hp).mpr ⟨0, rfl⟩)
  obtain ⟨y, hy, hyodd⟩ := odd_in_cycle hx hp
  have hdy : d ∣ y := Finset.gcd_dvd hy
  obtain ⟨i, hi⟩ := (orbit_mem hp).mp hy
  have hnext : T k y ∈ cycleOf k x := (orbit_mem hp).mpr ⟨i + 1, by
    rw [Function.iterate_succ_apply', hi]⟩
  have hsum := dvd_mul_of_dvd_right (show d ∣ T k y from Finset.gcd_dvd hnext) 2
  rw [step_odd_eq hk hyodd] at hsum
  have hdk : d ∣ k := (Nat.dvd_add_iff_right (dvd_mul_of_dvd_right hdy 3)).mpr hsum
  apply Nat.dvd_antisymm (Nat.dvd_gcd hdx hdk)
  apply Finset.dvd_gcd
  intro z hz
  obtain ⟨j, rfl⟩ := (orbit_mem hp).mp hz
  have hcop : (Nat.gcd x k).Coprime 2 := hk.coprime_two_right.coprime_dvd_left (Nat.gcd_dvd_right x k)
  exact orbit_dvd hk hcop (Nat.gcd_dvd_right x k) (Nat.gcd_dvd_left x k) j

private theorem same_cycle {k x y : ℕ} (hp : x ∈ Function.periodicPts (T k))
    (hy : y ∈ cycleOf k x) : y ∈ Function.periodicPts (T k) ∧ cycleOf k y = cycleOf k x := by
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hy
  let m := Function.minimalPeriod (T k) x
  have hi' : i < m := Finset.mem_range.mp hi
  have hm : 0 < m := Function.minimalPeriod_pos_of_mem_periodicPts hp
  have hr : Function.IsPeriodicPt (T k) m x := Function.isPeriodicPt_minimalPeriod _ _
  have hpy := Function.mk_mem_periodicPts hm (hr.apply_iterate i)
  refine ⟨hpy, Finset.ext fun z => ?_⟩
  rw [orbit_mem hpy, orbit_mem hp]
  constructor
  · rintro ⟨j, hj⟩
    exact ⟨j + i, by simpa only [Function.iterate_add_apply] using hj⟩
  · rintro ⟨j, hj⟩
    have he : (T k)^[m - i] ((T k)^[i] x) = x := by
      rw [← Function.iterate_add_apply, Nat.sub_add_cancel hi'.le]
      exact hr.eq
    exact ⟨j + (m - i), by rwa [Function.iterate_add_apply, he]⟩

/-- When three divides the odd parameter, every positive periodic cycle has gcd divisible by three. -/
theorem three_dvd_cycle_gcd {k x : ℕ} (hk : Odd k) (h3 : 3 ∣ k) (hx : 0 < x)
    (hp : x ∈ Function.periodicPts (T k)) : 3 ∣ (cycleOf k x).gcd id := by
  obtain ⟨y, hy, ho⟩ := odd_in_cycle hx hp
  obtain ⟨i, hi⟩ := (orbit_mem hp).mp hy
  have hz : T k y ∈ cycleOf k x := (orbit_mem hp).mpr ⟨i + 1, by
    rw [Function.iterate_succ_apply', hi]⟩
  obtain ⟨hpz, he⟩ := same_cycle hp hz
  have hd : 3 ∣ T k y := by
    apply (show Nat.Coprime 3 2 by decide).dvd_mul_left.mp
    rw [step_odd_eq hk ho]
    exact dvd_add (dvd_mul_right 3 y) h3
  rw [← he, cycle_gcd hk (step_positive (hi ▸ orbit_positive hx i)) hpz]
  exact Nat.dvd_gcd hd h3

/-- The count of primitive cycles equals the count of their least positive periodic points. -/
theorem count_by_minima {k : ℕ} (hk : Odd k) : (primitiveCycles k).ncard =
    {x : ℕ | 0 < x ∧ x ∈ Function.periodicPts (T k) ∧ Nat.Coprime x k ∧
      ∀ i : ℕ, x ≤ (T k)^[i] x}.ncard := by
  let R := {x : ℕ | 0 < x ∧ x ∈ Function.periodicPts (T k) ∧ Nat.Coprime x k ∧
    ∀ i : ℕ, x ≤ (T k)^[i] x}
  have he : cycleOf k '' R = primitiveCycles k := by
    ext C
    constructor
    · rintro ⟨x, ⟨hx, hp, hc, _⟩, rfl⟩
      exact ⟨x, hx, hp, rfl, (cycle_gcd hk hx hp).trans hc⟩
    · rintro ⟨x, hx, hp, rfl, hc⟩
      let y := (cycleOf k x).min' (cycle_nonempty hp)
      have hy : y ∈ cycleOf k x := Finset.min'_mem _ _
      obtain ⟨i, hi⟩ := (orbit_mem hp).mp hy
      have hypos := hi ▸ orbit_positive hx i
      obtain ⟨hpy, hye⟩ := same_cycle hp hy
      refine ⟨y, ⟨hypos, hpy, ?_, ?_⟩, hye⟩
      · rw [Nat.Coprime, ← cycle_gcd hk hypos hpy, hye]
        exact hc
      · intro j
        apply Finset.min'_le
        rw [← hye]
        exact (orbit_mem hpy).mpr ⟨j, rfl⟩
  have hinj : Set.InjOn (cycleOf k) R := by
    intro x hx y hy hxy
    have hxa : y ∈ cycleOf k x := hxy ▸ (orbit_mem hy.2.1).mpr ⟨0, rfl⟩
    have hya : x ∈ cycleOf k y := hxy ▸ (orbit_mem hx.2.1).mpr ⟨0, rfl⟩
    obtain ⟨i, hi⟩ := (orbit_mem hx.2.1).mp hxa
    obtain ⟨j, hj⟩ := (orbit_mem hy.2.1).mp hya
    exact le_antisymm (hi ▸ hx.2.2.2 i) (hj ▸ hy.2.2.2 j)
  rw [← he, hinj.ncard_image]

/-- Each positive odd count is attained by the least periodic points for a parameter coprime to six. -/
def H1 : Prop := ∀ n : ℕ, Odd n → ∃ k : ℕ, Nat.Coprime k 6 ∧
  {x : ℕ | 0 < x ∧ x ∈ Function.periodicPts (T k) ∧ Nat.Coprime x k ∧
    ∀ i : ℕ, x ≤ (T k)^[i] x}.ncard = n

/-- Each positive even count is attained by the same least-point count. -/
def H2 : Prop := ∀ n : ℕ, 0 < n → Even n → ∃ k : ℕ, Nat.Coprime k 6 ∧
  {x : ℕ | 0 < x ∧ x ∈ Function.periodicPts (T k) ∧ Nat.Coprime x k ∧
    ∀ i : ℕ, x ≤ (T k)^[i] x}.ncard = n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a226662.main := by
  intro h₁ h₂ n hn
  have he := n.even_or_odd.elim (h₂ n hn) (h₁ n)
  obtain ⟨k, hk, hc⟩ := he
  have ho := (hk.coprime_dvd_right (show 2 ∣ 6 by decide)).odd_of_right
  exact ⟨k, ho, (count_by_minima ho).trans hc⟩

/-- The least-point conditions are equivalent to the original cycle-count claim. -/
theorem target_iff_minima : (type_of% @OMA.S_oeis_a226662.main) ↔ H1 ∧ H2 := by
  refine ⟨fun h => ?_, fun ⟨h₁, h₂⟩ => main h₁ h₂⟩
  have get (n : ℕ) (hn : 0 < n) : ∃ k : ℕ, Nat.Coprime k 6 ∧
      {x : ℕ | 0 < x ∧ x ∈ Function.periodicPts (T k) ∧ Nat.Coprime x k ∧
        ∀ i : ℕ, x ≤ (T k)^[i] x}.ncard = n := by
    obtain ⟨k, hk, hc⟩ := h n hn
    have h3 : ¬ 3 ∣ k := by
      intro h3
      obtain ⟨C, hC⟩ := Set.nonempty_of_ncard_ne_zero (hc.symm ▸ hn.ne')
      obtain ⟨x, hx, hp, rfl, hg⟩ := hC
      have hd := three_dvd_cycle_gcd hk h3 hx hp
      rw [hg] at hd
      exact (by decide : ¬ 3 ∣ 1) hd
    have hc3 : Nat.Coprime k 3 := ((Nat.prime_three.coprime_iff_not_dvd).mpr h3).symm
    have hcop : Nat.Coprime k 6 := hk.coprime_two_right.mul_right hc3
    exact ⟨k, hcop, (count_by_minima hk).symm.trans hc⟩
  exact ⟨fun n hn => get n (by obtain ⟨i, hi⟩ := hn; omega), fun n hn _ => get n hn⟩

end OMA.R_oeis_a226662_R1
