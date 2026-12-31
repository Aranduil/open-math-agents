import OMAReductions.R_oeis_a247225_R2_H1_R1_H2_R1

open OMA.S_oeis_a247225 OMA.R_oeis_a247225_R2 OMA.R_oeis_a247225_R2_H1_R1_H2_R1

/-- The last non-coprime term before a coprime pair is a legal anchor. -/
private lemma boundary {d : ℕ}
    (hits : ∀ B : ℕ, ∃ i ≥ B, ¬ d.Coprime (a i)) (pairs : (∀ B : ℕ, ∃ i ≥ B, Nat.Coprime d (a i) ∧ Nat.Coprime d (a (i+1)))) (B : ℕ) :
    ∃ s ≥ B, ¬ d.Coprime (a s) ∧ d.Coprime (a (s+1)) ∧ d.Coprime (a (s+2)) := by
  classical
  obtain ⟨i,hi,bad⟩ := hits B
  obtain ⟨j,hj,good,nextGood⟩ := pairs (i+1)
  let S := (Finset.Icc i j).filter (fun t => ¬ d.Coprime (a t))
  have nonempty : S.Nonempty := ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl,by omega⟩,bad⟩⟩
  let s := S.max' nonempty
  obtain ⟨range,noncop⟩ := Finset.mem_filter.mp (Finset.max'_mem S nonempty)
  obtain ⟨lower,upper⟩ := Finset.mem_Icc.mp range
  change i ≤ s at lower
  change s ≤ j at upper
  change ¬ d.Coprime (a s) at noncop
  have lt : s < j := lt_of_le_of_ne upper (fun eq => noncop (eq ▸ good))
  have after (t : ℕ) (st : s < t) (tj : t ≤ j) : d.Coprime (a t) := by
    by_contra nt
    have mem : t∈S := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega,tj⟩,nt⟩
    exact (not_le_of_gt st) (Finset.le_max' S t mem)
  refine ⟨s,by omega,noncop,after _ (by omega) (by omega),?_⟩
  by_cases inside : s+2 ≤ j
  · exact after _ (by omega) inside
  · rwa [show s+2 = j+1 by omega]

theorem OMA.solution : OMA.R_oeis_a247225_R2_H1_R1_H2_R1.H2 := by
  intro d hd hits pairs e he
  by_contra! missing
  obtain ⟨B,hB⟩ := eventually_above (d^e)
  obtain ⟨s,hs,touch,c1,c2⟩ := boundary hits pairs (max 2 B)
  let k := s-2
  have ea : (terms k).getD 2 0 = a s := by
    rw [recent_eq k 2 (by decide)]; congr 1; dsimp [k]; omega
  have eb : (terms k).getD 0 0 = a (s+2) := by
    rw [recent_eq k 0 (by decide)]; congr 1; dsimp [k]; omega
  have ec : (terms k).getD 1 0 = a (s+1) := by
    rw [recent_eq k 1 (by decide)]; congr 1; dsimp [k]; omega
  obtain ⟨q,hq,qd,qa⟩ := Nat.Prime.not_coprime_iff_dvd.mp touch
  have pos : 0 < d^e := pow_pos (by omega) _
  have share : 1 < Nat.gcd (d^e) ((terms k).getD 2 0) := by
    rw [ea]
    exact hq.one_lt.trans_le (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ pos)
      (Nat.dvd_gcd (qd.trans (dvd_pow_self d (by omega))) qa))
  have cop : Nat.Coprime (d^e) ((terms k).getD 0 0 * (terms k).getD 1 0) := by
    rw [eb,ec]; exact (Nat.coprime_mul_iff_right.mpr ⟨c2,c1⟩).pow_left e
  have fresh : d^e ∉ terms k := by
    intro h
    obtain ⟨i,hi,eq⟩ := prefix_contains_value h
    exact missing i hi eq
  have le : next (terms k) ≤ d^e := Nat.sInf_le ⟨pos,fresh,share,cop⟩
  rw [next_eq] at le
  exact (not_le_of_gt (hB _ (by dsimp [k]; omega))) le
