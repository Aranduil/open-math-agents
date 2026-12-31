import OMAStatements.S_oeis_a339659

open OMA.S_oeis_a339659 Polynomial Finset

private def c (j : ℕ) := (2*j).choose j / (j+1)

-- Compute only the coefficients up to the requested degree.
private def B : ℕ → ℕ → ℕ
  | 0,k => if k=0 then 1 else 0
  | n+1,k => ∑ i ∈ range (k+1), B n i *
    (if n+1 ∣ k-i then (c (n+1)).choose ((k-i)/(n+1)) else 0)

private lemma viaB (n k : ℕ) :
    (∏ j ∈ Icc 1 n, (1+X^j : ℕ[X])^c j).coeff k = B n k := by
  induction n generalizing k with
  | zero => simp [B,coeff_one]
  | succ n ih =>
    rw [prod_Icc_succ_top (by omega),coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,B]
    refine sum_congr rfl fun i _ => ?_
    have z := coeff_expand (R:=ℕ) (by omega : 0 < n+1) ((1+X)^c (n+1)) (k-i)
    rw [map_pow,map_add,map_one,expand_X,coeff_one_add_X_pow,Nat.cast_id] at z
    rw [ih,z]

-- The 15 possible edges of a graph on six vertices are numbered
-- by columns in the strict upper triangle of its adjacency matrix.
private abbrev G (m : ℕ) := SimpleGraph.fromRel fun i j : Fin 6 =>
  i < j ∧ m.testBit (j.val*(j.val-1)/2 + i.val) = true

private def degrees (m : ℕ) := univ.val.map fun i => (G m).degree i

private def masks : List ℕ :=
  [1099, 1100, 1101, 1103, 1108, 1109, 1110, 1111, 1118, 1119, 1140, 1143, 1151, 1182, 1183, 1184,
    1191, 1214, 1215, 1246, 1247, 1259, 1260, 1263, 1270, 1271, 1278, 1279, 1471, 1531, 1532,
    1533, 1535, 1983, 2047, 3294, 3295, 3306, 3307, 3308, 3310, 3311, 3326, 3327, 3440, 3447,
    3451, 3452, 3455, 3578, 3579, 3582, 3583, 3903, 3967, 4094, 4095, 7672, 7673, 7675, 7679,
    7903, 7915, 7934, 7935, 8187, 8191, 16350, 16351, 16383, 32767]

private def W := (masks.map degrees).toFinset

set_option maxHeartbeats 3000000 in
private lemma count : W.card = 71 := by decide +kernel

set_option maxHeartbeats 3000000 in
private lemma shape : ∀ m ∈ masks, (∀ d ∈ degrees m, 1 ≤ d) ∧ Even (degrees m).sum := by
  decide +kernel

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a339659.main) := by
  intro h
  have b : A304787 5 = 67 := (viaB 5 5).trans (by decide +kernel)
  have s : 71 ≤ colSum 6 := by
    rw [← count,← Set.ncard_coe_finset]
    refine Set.ncard_le_ncard ?_ ?_
    · intro t ht
      obtain ⟨m,hm,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ht)
      exact ⟨by simp [degrees],(shape m hm).1,(shape m hm).2,G m,inferInstance,rfl⟩
    apply (Set.finite_range fun f : Fin 6 → Fin 6 => univ.val.map fun i => (f i : ℕ)).subset
    rintro t ⟨_,_,_,g,inst,e⟩
    exact ⟨fun i => ⟨g.degree i,by simpa using g.degree_lt_card_verts i⟩,by simpa using e⟩
  rw [h 6 (by decide),show 6 - 1 = 5 by decide,b] at s
  omega
