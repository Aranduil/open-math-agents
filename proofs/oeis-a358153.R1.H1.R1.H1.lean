import OMAReductions.R_oeis_a358153_R1_H1_R1
import Mathlib

/-!
# Every prime recurs on the greedy square spiral

The spiral leaves every bounded region permanently, so a prime appearing only
finitely often can be introduced far out without creating a diagonal conflict.
At the first changed cell we strictly decrease the value. At later changed
cells a sufficiently large power separates the values and preserves injectivity.
-/

namespace SpiralPrimes
open OMA.S_oeis_a358153

private lemma more (r : ℕ) :
    moves (r+1) = moves r ++ List.replicate (r/2+1) (dir r) := by
  simp [moves, List.range_succ]

private lemma block (k : ℕ) :
    moves (4*(k+1)) = moves (4*k) ++
      (List.replicate (2*k+1) (1,0) ++ (List.replicate (2*k+1) (0,-1) ++
        (List.replicate (2*k+2) (-1,0) ++ List.replicate (2*k+2) (0,1)))) := by
  rw [show 4*(k+1) = 4*k+1+1+1+1 by omega, more, more, more, more]
  simp only [List.append_assoc, dir, show 4*k%4 = 0 by omega, show (4*k+1)%4 = 1 by omega,
    show (4*k+1+1)%4 = 2 by omega, show (4*k+1+1+1)%4 = 3 by omega,
    show 4*k/2+1 = 2*k+1 by omega, show (4*k+1)/2+1 = 2*k+1 by omega,
    show (4*k+1+1)/2+1 = 2*k+2 by omega, show (4*k+1+1+1)/2+1 = 2*k+2 by omega]
  rfl

private lemma corner (k : ℕ) :
    (moves (4*k)).sum = (-(k:ℤ), (k:ℤ)) ∧ 4*k ≤ (moves (4*k)).length := by
  induction k with
  | zero => simp [moves]; rfl
  | succ k ih =>
    rw [block]
    constructor
    · ext <;> simp [ih.1, List.sum_replicate]
      ring
    · simp only [List.length_append, List.length_replicate]
      omega

private lemma stable (r s j : ℕ) (hrs : r ≤ s) (hj : j ≤ (moves r).length) :
    (moves s).take j = (moves r).take j := by
  induction s, hrs using Nat.le_induction with
  | base => rfl
  | succ t _ ih =>
    rw [more]
    have ht : j ≤ (moves t).length := by
      have h := congrArg List.length ih
      simp only [List.length_take] at h
      omega
    rw [List.take_append_of_le_length ht, ih]

private lemma escapes (M : ℕ) :
    ∃ N : ℕ, ∀ j ≥ N, M ≤ (pos j).1.natAbs ∨ M ≤ (pos j).2.natAbs := by
  refine ⟨(moves (4*M)).length + 1, ?_⟩
  intro j hj
  have hex : ∃ t : ℕ, j < (moves (4*(M+t+1))).length := by
    refine ⟨j, ?_⟩
    have := (corner (M+j+1)).2
    omega
  let k := M + Nat.find hex
  have hkm : M ≤ k := Nat.le_add_right _ _
  have hu : j < (moves (4*(k+1))).length := Nat.find_spec hex
  have hl : (moves (4*k)).length ≤ j := by
    by_cases h0 : Nat.find hex = 0
    · simpa [k, h0] using Nat.le_of_succ_le hj
    · have hm := Nat.find_min hex (m := Nat.find hex - 1) (by omega)
      rw [show M + (Nat.find hex - 1) + 1 = k by unfold k; omega] at hm
      exact le_of_not_gt hm
  have hk := (corner k).2
  have hs : 4*(k+1) ≤ 2*j+2 := by omega
  unfold pos
  rw [stable _ _ _ hs hu.le, block, List.take_append, List.take_of_length_le hl]
  simp only [List.take_append, List.take_replicate, List.length_replicate, List.sum_append,
    List.sum_replicate, (corner k).1, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd]
  simp only [nsmul_eq_mul, mul_zero, mul_one, mul_neg, add_zero, zero_add]
  omega

private lemma diagSwap {x y : ℤ × ℤ} (h : Diag x y) : Diag y x := by
  unfold Diag at *
  constructor <;> omega

private lemma clear {a : ℕ → ℕ} {p : ℕ} (h : {i : ℕ | p ∣ a i}.Finite) :
    ∃ N : ℕ, ∀ i ≥ N, ∀ j, Diag (pos i) (pos j) → ¬ p ∣ a j := by
  obtain ⟨B,hB⟩ := (h.image (fun j => (pos j).1.natAbs + (pos j).2.natAbs)).bddAbove
  obtain ⟨N,hN⟩ := escapes (B+2)
  refine ⟨N, ?_⟩
  intro i hi j hd hj
  have hj' : (pos j).1.natAbs + (pos j).2.natAbs ≤ B := hB ⟨j,hj,rfl⟩
  have hi' := hN i hi
  unfold Diag at hd
  omega

private lemma factor {x y : ℕ} (h : 1 < Nat.gcd x y) :
    ∃ r, Nat.Prime r ∧ r ∣ x ∧ r ∣ y := by
  obtain ⟨r, hr, hd⟩ := Nat.exists_prime_and_dvd h.ne'
  exact ⟨r, hr, hd.trans (Nat.gcd_dvd_left ..), hd.trans (Nat.gcd_dvd_right ..)⟩

private lemma overlap {x y r : ℕ} (hx : 0 < x) (hr : r.Prime) (h : r ∣ x) (k : r ∣ y) :
    1 < Nat.gcd x y :=
  lt_of_lt_of_le hr.one_lt (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left y hx) (Nat.dvd_gcd h k))

private lemma apart {x y r : ℕ} (h : Nat.gcd x y = 1) (hr : r.Prime) (hx : r ∣ x)
    (hy : r ∣ y) : False :=
  hr.not_dvd_one (h ▸ Nat.dvd_gcd hx hy : r ∣ 1)

/-- The marked indices are pairwise non-diagonal. Replace the first marked value
by a smaller one and put a common prime on every marked value. -/
private lemma replaceImpossible {a : ℕ → ℕ} (ha : Valid a) (he : IsLexEarliest a)
    {p N n E x : ℕ} (hp : Nat.Prime p) (hE : 0 < E)
    (hbound : ∀ i, p ∣ a i → a i < p^E)
    (hclear : ∀ i ≥ N, ∀ j, Diag (pos i) (pos j) → ¬ p ∣ a j)
    (P : ℕ → Prop) (hn : P n) (hfirst : ∀ i, P i → n ≤ i)
    (hN : N ≤ n) (hfree : ∀ i j, P i → P j → ¬ Diag (pos i) (pos j))
    (hx : 0 < x) (hsmall : p^E * x < a n)
    (hdiv : ∀ r : ℕ, r.Prime → r ∣ x → r ∣ a n)
    (horth : ∀ j, Orth (pos n) (pos j) → ¬ P j → 1 < Nat.gcd x (a j)) : False := by
  classical
  let v := p^E * x
  let K := E + v
  let b := fun i => if i = n then v else if P i then p^K * a i else a i
  have hK : 0 < K := Nat.add_pos_left hE _
  have hpow : v < p^K :=
    lt_of_lt_of_le (Nat.lt_two_pow_self (n := v))
      (le_trans (Nat.pow_le_pow_right (by decide : 0 < 2) (show v ≤ K by unfold K; omega))
        (Nat.pow_le_pow_left hp.two_le K))
  have hv : p^E ≤ v := Nat.le_mul_of_pos_right _ hx
  have bn : b n = v := by simp [b]
  have bo (i : ℕ) (hi : ¬ P i) : b i = a i := by
    have hne : i ≠ n := by rintro rfl; exact hi hn
    simp [b, hne, hi]
  have bm (i : ℕ) (hi : P i) (hne : i ≠ n) : b i = p^K * a i := by simp [b, hi, hne]
  have hlarge (i : ℕ) (hi : P i) (hne : i ≠ n) : v < b i := by
    rw [bm i hi hne]
    exact hpow.trans_le (Nat.le_mul_of_pos_right _ (ha.1 i))
  have hmark (i : ℕ) (hi : P i) : p ∣ b i ∧ p^E ≤ b i := by
    by_cases hn' : i = n
    · rw [hn', bn]
      exact ⟨dvd_mul_of_dvd_left (dvd_pow_self p hE.ne') _, hv⟩
    · refine ⟨?_, hv.trans (hlarge i hi hn').le⟩
      rw [bm i hi hn']
      exact dvd_mul_of_dvd_left (dvd_pow_self p hK.ne') _
  have hpos (i : ℕ) : 0 < b i := by
    by_cases hi : P i
    · exact (pow_pos hp.pos E).trans_le (hmark i hi).2
    · rw [bo i hi]
      exact ha.1 i
  have hsep (i j : ℕ) (hi : P i) (hj : ¬ P j) : b i ≠ b j := by
    rw [bo j hj]
    intro eq
    have h := hmark i hi
    rw [eq] at h
    exact (hbound j h.1).not_ge h.2
  have hinj : Function.Injective b := by
    intro i j hij
    by_cases hi : P i
    · by_cases hj : P j
      · by_cases hni : i = n
        · by_cases hnj : j = n
          · exact hni.trans hnj.symm
          · rw [hni, bn] at hij
            exact ((hlarge j hj hnj).ne hij).elim
        · by_cases hnj : j = n
          · rw [hnj, bn] at hij
            exact ((hlarge i hi hni).ne hij.symm).elim
          · rw [bm i hi hni, bm j hj hnj] at hij
            exact ha.2.1 (Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos K) hij)
      · exact (hsep i j hi hj hij).elim
    · by_cases hj : P j
      · exact (hsep j i hj hi hij.symm).elim
      · rw [bo i hi, bo j hj] at hij
        exact ha.2.1 hij
  have hkeep (i : ℕ) (hi : i ≠ n) : a i ∣ b i := by
    by_cases hm : P i
    · rw [bm i hm hi]
      exact dvd_mul_left _ _
    · rw [bo i hm]
  have hnear (j : ℕ) (hj : Orth (pos n) (pos j)) : 1 < Nat.gcd (b n) (b j) := by
    by_cases hm : P j
    · exact overlap (hpos _) hp (hmark _ hn).1 (hmark _ hm).1
    · obtain ⟨r, hr, hrx, hrj⟩ := factor (horth j hj hm)
      rw [bo j hm]
      refine overlap (hpos _) hr ?_ hrj
      rw [bn]
      exact dvd_mul_of_dvd_right hrx _
  have hshare (i j : ℕ) (h : Orth (pos i) (pos j)) : 1 < Nat.gcd (b i) (b j) := by
    by_cases hi : i = n
    · subst i
      exact hnear j h
    by_cases hj : j = n
    · subst j
      rw [Nat.gcd_comm]
      exact hnear i (by unfold Orth at *; omega)
    obtain ⟨r, hr, hri, hrj⟩ := factor (ha.2.2.1 i j h)
    exact overlap (hpos _) hr (hri.trans (hkeep i hi)) (hrj.trans (hkeep j hj))
  have hsupport (i r : ℕ) (hr : r.Prime) (hd : r ∣ b i) :
      r ∣ a i ∨ r = p ∧ P i := by
    have key (l : ℕ) (hl : r ∣ p^l) : r = p :=
      (Nat.prime_dvd_prime_iff_eq hr hp).mp (hr.dvd_of_dvd_pow hl)
    by_cases hi : i = n
    · subst i
      rw [bn] at hd
      rcases hr.dvd_mul.mp hd with h | h
      · exact Or.inr ⟨key _ h, hn⟩
      · exact Or.inl (hdiv r hr h)
    by_cases hm : P i
    · rw [bm i hm hi] at hd
      rcases hr.dvd_mul.mp hd with h | h
      · exact Or.inr ⟨key _ h, hm⟩
      · exact Or.inl h
    · rw [bo i hm] at hd
      exact Or.inl hd
  have hdiag (i j : ℕ) (h : Diag (pos i) (pos j)) : Nat.gcd (b i) (b j) = 1 := by
    change Nat.Coprime _ _
    by_contra hc
    obtain ⟨r,hr,hri,hrj⟩ := Nat.Prime.not_coprime_iff_dvd.mp hc
    have si := hsupport i r hr hri
    have sj := hsupport j r hr hrj
    rcases si with hi | ⟨rfl, hi⟩
    · rcases sj with hj | ⟨rfl, hj⟩
      · exact apart (ha.2.2.2 i j h) hr hi hj
      · exact hclear j (hN.trans (hfirst _ hj)) i (diagSwap h) hi
    · rcases sj with hj | ⟨_, hj⟩
      · exact hclear i (hN.trans (hfirst _ hi)) j h hj
      · exact hfree i j hi hj h
  have hle : a n ≤ v := by
    rw [he n]
    apply Nat.sInf_le
    exact ⟨b, ⟨hpos, hinj, hshare, hdiag⟩, fun i hi => bo i fun h => hi.not_ge (hfirst i h), bn⟩
  exact hsmall.not_ge hle

/-- If a prime occurred only finitely often, a late set of pairwise
non-diagonal cells could be relabelled with that prime. A new large prime
supplies such a set. With bounded prime support one cell suffices. -/
private theorem recurrence {a : ℕ → ℕ} (ha : Valid a) (he : IsLexEarliest a)
    {p : ℕ} (hp : p.Prime) : {i : ℕ | p ∣ a i}.Infinite := by
  classical
  intro hf
  obtain ⟨N, hclear⟩ := clear hf
  obtain ⟨B, hB⟩ := (hf.image a).bddAbove
  let E := B + 1
  have he' : 0 < E := Nat.succ_pos _
  have hbound (i : ℕ) (hi : p ∣ a i) : a i < p^E := by
    have h : a i ≤ B := hB ⟨i,hi,rfl⟩
    exact lt_trans (show a i < E by unfold E; omega)
      (Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_left hp.two_le E))
  obtain ⟨L, hL⟩ := ((Set.finite_Iio N).image a).bddAbove
  let T := max L (p^E)
  have hT : ∀ i, i < N → a i ≤ T :=
    fun i hi => le_trans (hL ⟨i, hi, rfl⟩) (le_max_left ..)
  by_cases fresh : ∃ q : ℕ, q.Prime ∧ T < q ∧ ∃ i, q ∣ a i
  · obtain ⟨q, hq, hbig, hqex⟩ := fresh
    let n := Nat.find hqex
    have hn : q ∣ a n := Nat.find_spec hqex
    have hnN : N ≤ n := by
      by_contra! h
      exact hbig.not_ge ((Nat.le_of_dvd (ha.1 _) hn).trans (hT _ h))
    obtain ⟨x, hx⟩ := hn
    have hpos : 0 < x := Nat.pos_of_ne_zero (by
      intro h
      exact (ha.1 n).ne' (by rw [hx, h, mul_zero]))
    refine replaceImpossible ha he hp he' hbound hclear (fun i => q ∣ a i)
      (n := n) (hx.symm ▸ dvd_mul_right q x) (fun _ hi => Nat.find_min' hqex hi) hnN
      (fun i j hi hj hd => apart (ha.2.2.2 i j hd) hq hi hj) hpos ?_ ?_ ?_
    · rw [hx]
      exact Nat.mul_lt_mul_of_pos_right ((le_max_right L (p^E)).trans_lt hbig) hpos
    · intro r _ hr
      rw [hx]
      exact dvd_mul_of_dvd_right hr _
    · intro j hj hnj
      obtain ⟨r, hr, hrn, hrj⟩ := factor (ha.2.2.1 n j hj)
      rw [hx] at hrn
      refine overlap hpos hr ?_ hrj
      rcases hr.dvd_mul.mp hrn with hrq | hrx
      · rw [(Nat.prime_dvd_prime_iff_eq hr hq).mp hrq] at hrj
        exact (hnj hrj).elim
      · exact hrx
  · let F := (Finset.range (T+1)).powerset
    let rad := fun s : Finset ℕ => ∏ r ∈ s, r
    obtain ⟨C,hC⟩ := (F.finite_toSet.image rad).bddAbove
    have unbounded : ∃ n, max T (p^E*C) < a n := by
      by_contra! small
      exact (Set.infinite_of_injective_forall_mem ha.2.1
        (s := Set.Iic (max T (p^E*C))) small) (Set.finite_Iic _)
    obtain ⟨n,hn⟩ := unbounded
    have hnN : N ≤ n := by
      by_contra! h
      exact hn.not_ge ((hT _ h).trans (le_max_left ..))
    let x := rad (a n).primeFactors
    have hsup : (a n).primeFactors ∈ F := by
      apply Finset.mem_powerset.mpr
      intro r hr
      obtain ⟨hrp, hrd, _⟩ := Nat.mem_primeFactors.mp hr
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le (le_of_not_gt
        (fun h => fresh ⟨r,hrp,h,n,hrd⟩)))
    have hx : x ≤ C := hC ⟨_,hsup,rfl⟩
    have hpos : 0 < x := Finset.prod_pos fun _ h => (Nat.prime_of_mem_primeFactors h).pos
    refine replaceImpossible ha he hp he' hbound hclear (fun i => i = n)
      (n := n) rfl (fun _ hi => hi.ge) hnN ?_ hpos
      ((Nat.mul_le_mul_left (p^E) hx).trans_lt ((le_max_right ..).trans_lt hn)) ?_ ?_
    · rintro i j rfl rfl
      simp [Diag]
    · intro r _ hr
      exact hr.trans (Nat.prod_primeFactors_dvd (a n))
    · intro j hj _
      obtain ⟨r, hr, hrn, hrj⟩ := factor (ha.2.2.1 n j hj)
      exact overlap hpos hr (Finset.dvd_prod_of_mem (fun i : ℕ => i)
        (Nat.mem_primeFactors.mpr ⟨hr, hrn, (ha.1 n).ne'⟩)) hrj

end SpiralPrimes

theorem OMA.solution : OMA.R_oeis_a358153_R1_H1_R1.H1 := by
  intro a _ ha he p hp
  exact SpiralPrimes.recurrence ha he hp
