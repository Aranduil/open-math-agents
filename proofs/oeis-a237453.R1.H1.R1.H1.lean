import OMAReductions.R_oeis_a237453_R1_H1_R1

namespace A237453Dirichlet

open OMA.S_oeis_a237453

private theorem count_bounds (p : ℕ) (hp : p.Prime) :
    0 < p.primeCounting ∧ p.primeCounting < p := by
  have hp2 := hp.two_le
  have incl : p.primesLE ⊆ Finset.Icc 2 p := by
    intro q hq
    exact Finset.mem_Icc.mpr ⟨(Nat.prime_of_mem_primesLE hq).two_le, Nat.le_of_mem_primesLE hq⟩
  have hcard := Finset.card_le_card incl
  rw [Nat.primesLE_card_eq_primeCounting, Nat.card_Icc] at hcard
  have hpos : 0 < p.primeCounting := by
    rw [← Nat.primesLE_card_eq_primeCounting, Finset.card_pos]
    exact ⟨p, Nat.mem_primesLE.mpr ⟨le_rfl, hp⟩⟩
  exact ⟨hpos, by omega⟩

private theorem progression_inf (p m r : ℕ) (hp : p.Prime) (hm : 0 < m)
    (hcop : (p*r + p.primeCounting).Coprime m) :
    Set.Infinite {n : ℕ | n ≡ r [MOD m] ∧ P n p} := by
  let c := p*r + p.primeCounting
  have hπ := count_bounds p hp
  have hcp : c.Coprime p := by
    apply Nat.Coprime.symm
    apply hp.coprime_iff_not_dvd.mpr
    intro h
    have hd := Nat.dvd_sub h (dvd_mul_right p r)
    change p ∣ p*r+p.primeCounting-p*r at hd
    rw [Nat.add_sub_cancel_left] at hd
    exact (not_le_of_gt hπ.2) (Nat.le_of_dvd hπ.1 hd)
  have hcpM : c.Coprime (p*m) := hcp.mul_right hcop
  apply Set.infinite_iff_exists_gt.mpr
  intro B
  let A := max p B
  have hpm : 0 < p*m := Nat.mul_pos hp.pos hm
  obtain ⟨q,hq,hprime,hmod⟩ :=
    Nat.forall_exists_prime_gt_and_modEq (c+(p*m)*A) (Nat.ne_of_gt hpm) hcpM
  have hcq : c ≤ q := by omega
  obtain ⟨k,hk⟩ := (Nat.modEq_iff_dvd' hcq).mp hmod.symm
  have hqEq : q = c+(p*m)*k := by omega
  have hkA : A < k := by
    by_contra! h
    have h' := Nat.mul_le_mul_left (p*m) h
    omega
  let n := r+m*k
  have hkn : k ≤ n := (Nat.le_mul_of_pos_left k hm).trans (Nat.le_add_left _ _)
  have hpA : p ≤ A := le_max_left p B
  have hBA : B ≤ A := le_max_right p B
  refine ⟨n, ⟨?_, hp, by omega, ?_⟩, by omega⟩
  · show (r+m*k)%m = r%m
    simp
  · have eq : p*n+p.primeCounting = q := by
      rw [hqEq]
      dsimp [n,c]
      ring
    exact eq.symm ▸ hprime

private theorem progression_coprime (p m r : ℕ) (hp : p.Prime) (hm : 0 < m)
    (hinf : Set.Infinite {n : ℕ | n ≡ r [MOD m] ∧ P n p}) :
    (p*r + p.primeCounting).Coprime m := by
  let c := p*r+p.primeCounting
  let d := c.gcd m
  by_contra h
  change d ≠ 1 at h
  have hdpos : 0 < d := Nat.gcd_pos_of_pos_right _ hm
  obtain ⟨n,hn,hnD⟩ := Set.infinite_iff_exists_gt.mp hinf d
  have hcong : n ≡ r [MOD m] := hn.1
  let q := p*n+p.primeCounting
  have hprime : q.Prime := hn.2.2.2
  have hcong' : q ≡ c [MOD m] := ((Nat.ModEq.refl p).mul hcong).add (Nat.ModEq.refl _)
  have hdiv : d ∣ q := by
    apply Nat.modEq_zero_iff_dvd.mp
    exact (hcong'.of_dvd (Nat.gcd_dvd_right c m)).trans
      (Nat.modEq_zero_iff_dvd.mpr (Nat.gcd_dvd_left c m))
  have eq : d=q := ((Nat.dvd_prime hprime).mp hdiv).resolve_left h
  have hnum : n ≤ q := (Nat.le_mul_of_pos_left n hp.pos).trans (Nat.le_add_right _ _)
  omega

private theorem positive_two (n : ℕ) (hn : 4 < n) (hp : (2*n+1).Prime) : 0 < a n := by
  have hfinite : {p : ℕ | P n p}.Finite :=
    (Set.finite_lt_nat n).subset (fun p hp => hp.2.1)
  unfold a
  apply (Set.ncard_pos hfinite).mpr
  refine ⟨2, Nat.prime_two, by omega, ?_⟩
  simpa only [show Nat.primeCounting 2 = 1 by decide] using hp

theorem solution : OMA.R_oeis_a237453_R1_H1_R1.H1 :=
  ⟨positive_two, fun p m r hp hm =>
    ⟨progression_coprime p m r hp hm, progression_inf p m r hp hm⟩⟩

end A237453Dirichlet

theorem OMA.solution : OMA.R_oeis_a237453_R1_H1_R1.H1 :=
  A237453Dirichlet.solution
