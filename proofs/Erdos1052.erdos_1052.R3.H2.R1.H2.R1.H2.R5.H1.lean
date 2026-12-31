import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R1_H2_R5


namespace UnitaryInverse

private theorem no_dvd_inc {p q : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hq : q.Prime) (hq2 : q ≠ 2) (hle : q ≤ p) : ¬p ∣ q+1 := by
  intro h
  have ha := hp.eq_two_or_odd.resolve_left hp2
  have hb := hq.eq_two_or_odd.resolve_left hq2
  by_cases he : q = p
  · subst q
    exact hp.not_dvd_one ((Nat.dvd_add_iff_right (dvd_refl p)).mpr h)
  · have := Nat.le_of_dvd (Nat.succ_pos q) h
    omega

private theorem top_test {P : Finset ℕ} {u v k : ℕ}
    (hp : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hu : u ≠ 0) (hv : v ≠ 0)
    (hb : u * (∏ p ∈ P, (p+1)) = v * (∏ p ∈ P, p))
    (hk : k.Prime) (hk2 : k ≠ 2) (hmax : ∀ p ∈ P, p ≤ k) :
    v.factorization k < u.factorization k ↔ k ∈ P := by
  have hpos : (∏ p ∈ P, p) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun p h => (hp p h).1.ne_zero
  have hinc : (∏ p ∈ P, (p+1)) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun p _ => Nat.succ_ne_zero p
  have ha := congrArg (fun t : ℕ => t.factorization k) hb
  simp only [Nat.factorization_mul hu hinc, Nat.factorization_mul hv hpos, Finsupp.add_apply] at ha
  have ha0 : (∏ p ∈ P, (p+1)).factorization k = 0 := by
    apply Nat.factorization_eq_zero_of_not_dvd
    intro hd
    obtain ⟨q,hq,hdq⟩ := (hk.prime.dvd_finsetProd_iff _).mp hd
    exact no_dvd_inc hk hk2 (hp q hq).1 (hp q hq).2 (hmax q hq) hdq
  rw [ha0, Nat.add_zero] at ha
  constructor
  · intro hl
    have hd := Nat.dvd_of_factorization_pos (n := ∏ p ∈ P, p) (p := k) (by omega)
    obtain ⟨q,hq,hdq⟩ := (hk.prime.dvd_finsetProd_iff _).mp hd
    rwa [((Nat.prime_dvd_prime_iff_eq hk (hp q hq).1).mp hdq)]
  · intro h
    have hd : k ∣ ∏ p ∈ P, p := Finset.dvd_prod_of_mem id h
    have := hk.factorization_pos_of_dvd hpos hd
    omega

/-- Odd primes dividing the reduced denominator of v/u. -/
def excess (u v : ℕ) : Finset ℕ :=
  u.primeFactors.filter fun p => p ≠ 2 ∧ v.factorization p < u.factorization p

theorem recover_top {P : Finset ℕ} {u v : ℕ} (hn : P.Nonempty)
    (hp : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hu : u ≠ 0) (hv : v ≠ 0)
    (hb : u * (∏ p ∈ P, (p+1)) = v * (∏ p ∈ P, p)) :
    ∃ he : (excess u v).Nonempty, (excess u v).max' he = P.max' hn := by
  let r := P.max' hn
  have hr : r ∈ P := P.max'_mem hn
  have htop := (top_test hp hu hv hb (hp r hr).1 (hp r hr).2 (fun p h => P.le_max' p h)).2 hr
  have hre : r ∈ excess u v := Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr
    ⟨(hp r hr).1, Nat.dvd_of_factorization_pos (by omega), hu⟩, (hp r hr).2, htop⟩
  refine ⟨⟨r,hre⟩, le_antisymm (Finset.max'_le _ _ _ fun k h => ?_) (Finset.le_max' _ _ hre)⟩
  by_contra! ht
  obtain ⟨hk,hk2,hd⟩ := Finset.mem_filter.mp h
  have hkp : k.Prime := Nat.prime_of_mem_primeFactors hk
  have hmem := (top_test hp hu hv hb hkp hk2 (fun p hm => (P.le_max' p hm).trans ht.le)).1 hd
  exact (not_lt_of_ge (P.le_max' k hmem)) ht

/-- Each successful step removes the largest simple prime and corrects the ratio. -/
def peel : ℕ → ℕ → ℕ → Finset ℕ
  | 0, _, _ => ∅
  | t+1, u, v =>
    if h : (excess u v).Nonempty then
      let p := (excess u v).max' h
      insert p (peel t (u*(p+1)) (v*p))
    else ∅

theorem peel_spec {P : Finset ℕ} {u v t : ℕ} (ht : P.card ≤ t)
    (hp : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hu : u ≠ 0) (hv : v ≠ 0)
    (hb : u * (∏ p ∈ P, (p+1)) = v * (∏ p ∈ P, p)) : peel t u v = P := by
  induction t generalizing P u v with
  | zero => simpa [peel] using (Finset.card_eq_zero.mp (by omega : P.card = 0)).symm
  | succ t ih =>
    rcases P.eq_empty_or_nonempty with rfl | hn
    · simp only [Finset.prod_empty, mul_one] at hb
      subst v
      simp [peel, excess]
    · obtain ⟨he,hm⟩ := recover_top hn hp hu hv hb
      rw [peel, dif_pos he, hm]
      let p := P.max' hn
      have hmem : p ∈ P := P.max'_mem hn
      have heq : peel t (u*(p+1)) (v*p) = P.erase p := by
        apply ih
        · rw [Finset.card_erase_of_mem hmem]; omega
        · exact fun q h => hp q (Finset.mem_of_mem_erase h)
        · exact mul_ne_zero hu (Nat.succ_ne_zero p)
        · exact mul_ne_zero hv (hp p hmem).1.ne_zero
        · rw [mul_assoc, mul_assoc v, P.mul_prod_erase (fun q => q+1) hmem,
              P.mul_prod_erase (fun q => q) hmem]
          exact hb
      exact (congrArg (insert p) heq).trans (Finset.insert_erase hmem)

theorem decode {P : Finset ℕ} {u v : ℕ}
    (hp : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hu : u ≠ 0) (hv : v ≠ 0)
    (hb : u * (∏ p ∈ P, (p+1)) = v * (∏ p ∈ P, p)) : peel u u v = P := by
  apply peel_spec _ hp hu hv hb
  suffices hsub : P ⊆ Finset.Icc 1 u by simpa using Finset.card_le_card hsub
  intro q hq
  let hn : P.Nonempty := ⟨q,hq⟩
  obtain ⟨he, hm⟩ := recover_top hn hp hu hv hb
  have he' := (excess u v).max'_mem he
  rw [hm] at he'
  exact Finset.mem_Icc.mpr ⟨(hp q hq).1.one_le, (P.le_max' q hq).trans
    (Nat.le_of_dvd (Nat.pos_of_ne_zero hu) (Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp he').1))⟩


end UnitaryInverse
namespace UnitaryInverse

private theorem primrec_eq (k u v : ℕ) :
    Nat.rec (motive := fun _ => ℕ → ℕ → Finset ℕ) (fun _ _ => ∅)
      (fun _ prev a b =>
        let E := a.primeFactors.filter fun p => p ≠ 2 ∧ b.factorization p < a.factorization p
        if h : E.Nonempty then
          let p := E.max' h
          insert p (prev (a*(p+1)) (b*p))
        else ∅) k u v = peel k u v := by
  induction k generalizing u v with
  | zero => rfl
  | succ k ih =>
    rw [peel]
    dsimp only [Nat.rec]
    split <;> simp_all [excess]

end UnitaryInverse

open UnitaryInverse in
 theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R1_H2_R5.H1 := by
  intro u v P hu hv hp hb
  rw [primrec_eq]
  exact decode hp hu hv hb
