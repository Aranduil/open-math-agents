import OMAReductions.R_oeis_a064114_R2_H2_R1_H2_R1

-- Step oeis-a064114.R2.H2.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a064114.R2.H2.R1.H2.R1
-- Credit: @SultanovIlnur

open OMA.S_oeis_a064114

private def usigB (m : ℕ) : ℕ :=
  ((List.range (m + 1)).filter fun d => 0 < d && m % d == 0 && Nat.gcd d (m / d) == 1).sum

private lemma mem_udiv_iff {m d : ℕ} (hm : 0 < m) :
    d ∈ unitaryDivisors m ↔
      d ∈ (List.range (m + 1)).filter (fun d => 0 < d && m % d == 0 && Nat.gcd d (m / d) == 1) := by
  simp only [unitaryDivisors, Finset.mem_filter, Nat.mem_divisors, List.mem_filter,
    List.mem_range, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, Nat.Coprime]
  constructor
  · rintro ⟨⟨hdvd, _⟩, hcop⟩
    have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hdvd hm
    have hdle : d ≤ m := Nat.le_of_dvd hm hdvd
    exact ⟨by omega, ⟨⟨hdpos, Nat.mod_eq_zero_of_dvd hdvd⟩, hcop⟩⟩
  · rintro ⟨_, ⟨⟨_, hmod⟩, hcop⟩⟩
    exact ⟨⟨Nat.dvd_of_mod_eq_zero hmod, by omega⟩, hcop⟩

private lemma usigB_eq (m : ℕ) (hm : 0 < m) : usigB m = usigma m := by
  unfold usigB usigma
  have hnd : ((List.range (m + 1)).filter fun d => 0 < d && m % d == 0 && Nat.gcd d (m / d) == 1).Nodup :=
    List.nodup_range.filter _
  have hsum : ∑ d ∈ ((List.range (m + 1)).filter fun d => 0 < d && m % d == 0 && Nat.gcd d (m / d) == 1).toFinset, d =
      ((List.range (m + 1)).filter fun d => 0 < d && m % d == 0 && Nat.gcd d (m / d) == 1).sum := by
    simpa using List.sum_toFinset id hnd
  rw [← hsum]
  congr 1
  ext d
  rw [List.mem_toFinset]
  exact (mem_udiv_iff hm).symm

private def tab64 : List ((ℕ × ℕ) × (List ℕ × List ℕ)) :=
  [((302, 3), ([1, 2], [1, 2])), ((303, 2), ([1, 3], [1, 3])), ((306, 7), ([1, 17, 18], [])), ((308, 3), ([28, 44], [])), ((309, 2), ([1, 3], [1, 3])), ((314, 3), ([1, 2], [1, 2])), ((321, 2), ([1, 3], [1, 3])), ((322, 3), ([1, 2, 7, 14, 23, 322], [1])), ((326, 3), ([1, 2], [1, 2])), ((327, 2), ([1, 3], [1, 3])), ((334, 3), ([1, 2], [1, 2])), ((338, 3), ([1, 2], [1, 2])), ((339, 2), ([1, 3], [1, 3])), ((342, 7), ([1, 2, 9], [])), ((346, 3), ([1, 2], [1, 2])), ((357, 2), ([3, 7, 17, 21, 51, 119], [3, 17, 21])), ((357, 4), ([7, 17], [])), ((358, 3), ([1, 2], [1, 2])), ((362, 3), ([1, 2], [1, 2])), ((363, 2), ([1, 3], [1, 3])), ((364, 3), ([4, 52], [])), ((374, 3), ([1, 17, 22, 34, 187], [1, 11, 17])), ((381, 2), ([1, 3], [1, 3])), ((382, 3), ([1, 2], [1, 2])), ((386, 3), ([1, 2], [1, 2])), ((393, 2), ([1, 3], [1, 3])), ((394, 3), ([1, 2], [1, 2])), ((398, 3), ([1, 2], [1, 2])), ((399, 2), ([1, 7, 19, 21, 57, 133], [3, 19, 21])), ((399, 4), ([1, 7], [])), ((406, 3), ([2, 7, 29, 406], [])), ((411, 2), ([1, 3], [1, 3])), ((417, 2), ([1, 3], [1, 3])), ((418, 3), ([2, 11, 22, 38, 209], [11, 19])), ((422, 3), ([1, 2], [1, 2])), ((429, 2), ([1, 3, 13, 33, 39, 143], [1, 33])), ((434, 3), ([1, 2, 31, 434], [])), ((442, 3), ([1, 13, 17, 26, 34, 221], [1, 2, 17])), ((446, 3), ([1, 2], [1, 2])), ((447, 2), ([1, 3], [1, 3])), ((453, 2), ([1, 3], [1, 3])), ((454, 3), ([1, 2], [1, 2])), ((458, 3), ([1, 2], [1, 2])), ((466, 3), ([1, 2], [1, 2])), ((471, 2), ([1, 3], [1, 3])), ((476, 3), ([7, 17], [])), ((478, 3), ([1, 2], [1, 2])), ((482, 3), ([1, 2], [1, 2])), ((483, 2), ([3, 7, 21, 23, 69, 161], [21, 23])), ((489, 2), ([1, 3], [1, 3])), ((494, 3), ([1, 2, 19, 26, 38, 247], [2, 19])), ((501, 2), ([1, 3], [1, 3])), ((502, 3), ([1, 2], [1, 2])), ((506, 3), ([1, 22, 23, 46, 253], [1, 2, 22])), ((507, 2), ([1, 3], [1, 3])), ((514, 3), ([1, 2], [1, 2])), ((518, 3), ([1, 7, 14, 518], [])), ((519, 2), ([1, 3], [1, 3])), ((526, 3), ([1, 2], [1, 2])), ((532, 3), ([1, 7], [])), ((537, 2), ([1, 3], [1, 3])), ((538, 3), ([1, 2], [1, 2])), ((542, 3), ([1, 2], [1, 2])), ((543, 2), ([1, 3], [1, 3])), ((554, 3), ([1, 2], [1, 2])), ((561, 2), ([1, 3, 17, 33, 51, 187], [11, 17])), ((562, 3), ([1, 2], [1, 2])), ((566, 3), ([1, 2], [1, 2])), ((573, 2), ([1, 3], [1, 3])), ((574, 3), ([14, 574], [])), ((578, 3), ([1, 2], [1, 2])), ((579, 2), ([1, 3], [1, 3])), ((586, 3), ([1, 2], [1, 2])), ((591, 2), ([1, 3], [1, 3])), ((597, 2), ([1, 3], [1, 3])), ((598, 3), ([2, 23, 26, 46, 299], [1, 2, 13]))]

private def isPP (q : ℕ) : Bool :=
  if q < 2 then false
  else
    let rec go (f d : ℕ) : Bool :=
      match f with
      | 0 => false
      | f + 1 =>
        if d > q then false
        else if q % d == 0 then
          let rec strip (g x : ℕ) : Bool :=
            match g with
            | 0 => false
            | g + 1 => if x == 1 then true else if x % d == 0 then strip g (x / d) else false
          strip 12 q
        else go f (d + 1)
    go (q + 1) 2

private def isGoodSub (m : ℕ) (l : List ℕ) : Bool :=
  l.Nodup && l.all fun d => 0 < d && d ≤ m && m % d == 0 && Nat.gcd d (m / d) == 1

private def checkOne (m q : ℕ) : Bool :=
  let u := usigB m
  if u < 2 * m then
    let D := 2 * m - u
    if 2 ≤ q && q * D + q ≤ u && (q * m) % 10 != 0 && Nat.gcd q m == 1 && isPP q then
      let e := u - q * D
      match tab64.lookup (m, q) with
      | some (s, t) => isGoodSub m s && isGoodSub m t && s.sum + q * t.sum == e
      | none => false
    else true
  else true

private theorem ok_ratio : ∀ k < 300,
    let m := 301 + k
    let u := usigB m
    u < 2 * m → u < 13 * (2 * m - u + 1) := by
  decide +kernel

private theorem ok_all : ∀ k < 300, ∀ q < 13, checkOne (301 + k) q = true := by
  decide +kernel

private lemma isPP_of_pow {p a : ℕ} (hp : p.Prime) (ha : 0 < a) (hlt : p ^ a < 13) :
    isPP (p ^ a) = true := by
  have hp2 : 2 ≤ p := hp.two_le
  have hple : p < 13 := by
    have : p ^ 1 ≤ p ^ a := Nat.pow_le_pow_right (by omega) ha
    simp only [pow_one] at this
    omega
  have hale : a ≤ 10 := by
    by_contra hgt
    have : 2 ^ 11 ≤ p ^ a :=
      (Nat.pow_le_pow_right (by omega) (by omega : 11 ≤ a)).trans (Nat.pow_le_pow_left hp2 a)
    omega
  have hall : ∀ p' < 13, ∀ a' < 11, (p'.Prime ∧ 0 < a' ∧ p' ^ a' < 13) → isPP (p' ^ a') = true := by
    decide +kernel
  exact hall p hple a (by omega) ⟨hp, ha, hlt⟩

private lemma toFinset_good {m : ℕ} (hm : 0 < m) {l : List ℕ} (hg : isGoodSub m l = true) :
    l.toFinset ⊆ unitaryDivisors m ∧ ∑ d ∈ l.toFinset, d = l.sum := by
  simp only [isGoodSub, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, beq_iff_eq] at hg
  constructor
  · intro d hd
    rw [List.mem_toFinset] at hd
    have h := hg.2 d hd
    rw [mem_udiv_iff hm]
    simp only [List.mem_filter, List.mem_range, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
    exact ⟨by omega, ⟨⟨h.1.1.1, h.1.2⟩, h.2⟩⟩
  · simpa using List.sum_toFinset id hg.1

theorem OMA.solution : OMA.R_oeis_a064114_R2_H2_R1_H2_R1.H1 := by
  intro m p a q D e hlo hhi hm hp ha hq hndvd h10 hD hus hqe hqle
  have hu_eq : usigB m = usigma m := usigB_eq m hm
  have hq2 : 2 ≤ q := by
    rw [hq]
    have hp2 : 2 ≤ p := hp.two_le
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ p ^ 1 := Nat.pow_le_pow_left hp2 1
      _ ≤ p ^ a := Nat.pow_le_pow_right (by omega) ha
  have hult : usigB m < 2 * m := by omega
  have hrat := ok_ratio (m - 301) (by omega)
  have hm_eq : 301 + (m - 301) = m := by omega
  rw [hm_eq] at hrat
  have hrat' := hrat hult
  have hD_eq : 2 * m - usigB m = D := by omega
  have hqlt : q < 13 := by
    have hmul : q * (D + 1) ≤ usigB m := by nlinarith
    rw [hD_eq] at hrat'
    nlinarith
  have hcop : Nat.Coprime q m := by
    rw [hq]
    exact (hp.coprime_iff_not_dvd.mpr hndvd).pow_left a
  have hpp : isPP q = true := by
    rw [hq]
    exact isPP_of_pow hp ha (hq ▸ hqlt)
  have h10m : (q * m) % 10 ≠ 0 := fun h => h10 (Nat.dvd_of_mod_eq_zero h)
  have hok := ok_all (m - 301) (by omega) q hqlt
  rw [hm_eq] at hok
  simp only [checkOne, hult, ↓reduceIte, hD_eq] at hok
  have hcond : (2 ≤ q && q * D + q ≤ usigB m && (q * m) % 10 != 0 && Nat.gcd q m == 1 && isPP q) = true := by
    simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, beq_iff_eq]
    exact ⟨⟨⟨⟨hq2, by linarith⟩, h10m⟩, hcop⟩, hpp⟩
  simp only [hcond, ↓reduceIte] at hok
  cases hlu : tab64.lookup (m, q) with
  | none => simp [hlu] at hok
  | some st =>
    rcases st with ⟨s, t⟩
    simp only [hlu, Bool.and_eq_true, beq_iff_eq] at hok
    have ⟨hs_sub, hs_sum⟩ := toFinset_good hm hok.1.1
    have ⟨ht_sub, ht_sum⟩ := toFinset_good hm hok.1.2
    refine ⟨s.toFinset, hs_sub, t.toFinset, ht_sub, ?_⟩
    rw [hs_sum, ht_sum, hok.2]
    exact Nat.sub_eq_of_eq_add (by rw [hu_eq, hqe, add_comm])
