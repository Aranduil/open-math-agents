import OMAStatements.S_oeis_a315697

namespace P_oeis_a315697

open PowerSeries Finset OMA.S_oeis_a315697
open _root_.Finset renaming Icc → iv, mem_Icc → inIv, sum_congr → sC, mem_filter → inF, mem_insert → inA, mem_map → inM
open _root_.Nat renaming mod_lt → modLt
private abbrev PS := PowerSeries
private abbrev Vx := ℤ × ℤ × Fin 12


def c0 : Fin 12 → ℤ
  | ⟨0, _⟩ => 3
  | ⟨1, _⟩ => -4
  | ⟨2, _⟩ => 2
  | ⟨3, _⟩ => -3
  | ⟨4, _⟩ => 1
  | ⟨5, _⟩ => -2
  | ⟨6, _⟩ => 1
  | ⟨7, _⟩ => -2
  | ⟨8, _⟩ => 0
  | ⟨9, _⟩ => -1
  | ⟨10, _⟩ => 0
  | ⟨11, _⟩ => -1

def c1 : Fin 12 → ℤ
  | ⟨0, _⟩ => -2
  | ⟨1, _⟩ => 4
  | ⟨2, _⟩ => -2
  | ⟨3, _⟩ => 4
  | ⟨4, _⟩ => -1
  | ⟨5, _⟩ => 3
  | ⟨6, _⟩ => 0
  | ⟨7, _⟩ => 2
  | ⟨8, _⟩ => 0
  | ⟨9, _⟩ => 2
  | ⟨10, _⟩ => 1
  | ⟨11, _⟩ => 1

def c2 : Fin 12 → ℤ
  | ⟨0, _⟩ => 4
  | ⟨1, _⟩ => -7
  | ⟨2, _⟩ => 3
  | ⟨3, _⟩ => -6
  | ⟨4, _⟩ => 2
  | ⟨5, _⟩ => -5
  | ⟨6, _⟩ => 1
  | ⟨7, _⟩ => -4
  | ⟨8, _⟩ => 0
  | ⟨9, _⟩ => -3
  | ⟨10, _⟩ => -1
  | ⟨11, _⟩ => -2

def c3 (j : Fin 12) := -c2 j
def c4 (j : Fin 12) := -c1 j
def c5 (j : Fin 12) := -c0 j

def L (y : ℤ) (j : Fin 12) : ℤ := max ((-7) * y + c0 j) ((8) * y + c1 j)
def Mv (y : ℤ) (j : Fin 12) : ℤ := max ((-12) * y + c2 j) ((12) * y + c3 j)
def Rv (y : ℤ) (j : Fin 12) : ℤ := max ((-8) * y + c4 j) ((7) * y + c5 j)

def D (v : Vx) : ℤ :=
  max (-v.1 + L v.2.1 v.2.2) (max (Mv v.2.1 v.2.2) (v.1 + Rv v.2.1 v.2.2))

lemma bdD (v : Vx) (d : ℤ) :
    D v ≤ d ↔
      -v.1 + ((-7) * v.2.1 + c0 v.2.2) ≤ d ∧
      -v.1 + ((8) * v.2.1 + c1 v.2.2) ≤ d ∧
      (-12) * v.2.1 + c2 v.2.2 ≤ d ∧
      (12) * v.2.1 + c3 v.2.2 ≤ d ∧
      v.1 + ((-8) * v.2.1 + c4 v.2.2) ≤ d ∧
      v.1 + ((7) * v.2.1 + c5 v.2.2) ≤ d := by
  simp only [D, L, Mv, Rv, max_le_iff, add_max]
  tauto

lemma D_v0 : D v0 = 0 := by
  decide

lemma D_nonneg (v : Vx) : 0 ≤ D v := by
  rcases v with ⟨x, y, j⟩
  fin_cases j <;> simp only [D, L, Mv, Rv, c0, c1, c2, c3, c4, c5] <;> omega

lemma D_eq_zero_imp (v : Vx) (h : D v = 0) : v = v0 := by
  rcases v with ⟨x, y, j⟩
  fin_cases j <;> simp only [D, L, Mv, Rv, v0, c0, c1, c2, c3, c4, c5, Prod.mk.injEq] at h ⊢ <;> first | omega | exact ⟨by omega, by omega, by decide⟩

lemma lip_edges : ∀ e ∈ E,
    let i := e.1
    let j := e.2.1
    let x := e.2.2.1
    let y := e.2.2.2
    ((-1) * x + (-7) * y + c0 j ≤ c0 i + 1 ∧
     (-1) * x + 8 * y + c1 j ≤ c1 i + 1 ∧
     (-12) * y + c2 j ≤ c2 i + 1 ∧
     12 * y + c3 j ≤ c3 i + 1 ∧
     1 * x + (-8) * y + c4 j ≤ c4 i + 1 ∧
     1 * x + 7 * y + c5 j ≤ c5 i + 1) ∧
    ((-1) * (-x) + (-7) * (-y) + c0 i ≤ c0 j + 1 ∧
     (-1) * (-x) + 8 * (-y) + c1 i ≤ c1 j + 1 ∧
     (-12) * (-y) + c2 i ≤ c2 j + 1 ∧
     12 * (-y) + c3 i ≤ c3 j + 1 ∧
     1 * (-x) + (-8) * (-y) + c4 i ≤ c4 j + 1 ∧
     1 * (-x) + 7 * (-y) + c5 i ≤ c5 j + 1) := by
  decide

lemma D_R_le {u v : Vx} (h : R u v) : D v ≤ D u + 1 := by
  rcases h with ⟨e, he, h1, h2, h3, h4⟩
  have hlip := (lip_edges e he).1
  have hself := (bdD u (D u)).1 le_rfl
  rw [bdD]
  rw [h1] at hself
  rw [h2, h3, h4]
  omega

lemma D_R_le_rev {u v : Vx} (h : R v u) : D v ≤ D u + 1 := by
  rcases h with ⟨e, he, h1, h2, h3, h4⟩
  have hlip := (lip_edges e he).2
  have hself := (bdD u (D u)).1 le_rfl
  rw [bdD]
  rw [h2, h3, h4] at hself
  rw [h1]
  omega

lemma D_adj_le {u v : Vx} (h : G.Adj u v) : D v ≤ D u + 1 := by
  rcases h.2 with h1 | h2
  · exact D_R_le h1
  · exact D_R_le_rev h2

lemma walkD {u v : Vx} (w : G.Walk u v) : D v ≤ D u + w.length := by
  induction w with
  | nil => simp
  | @cons a b c hab _ ih =>
    have h1 : D b ≤ D a + 1 := D_adj_le hab
    simp only [SimpleGraph.Walk.length_cons, Nat.cast_add, Nat.cast_one]
    omega

lemma q9a (x y : ℤ) (j i : Fin 12) (dx dy : ℤ)
    (he : (j, i, dx, dy) ∈ E) (hne : j ≠ i ∨ dx ≠ 0 ∨ dy ≠ 0) :
    G.Adj (x + dx, y + dy, i) (x, y, j) := by
  refine ⟨?_, Or.inr ⟨(j, i, dx, dy), he, rfl, rfl, rfl, rfl⟩⟩
  intro h
  rcases Prod.mk.inj h with ⟨h1, h2⟩
  rcases Prod.mk.inj h2 with ⟨h3, h4⟩
  omega

/-- For a fixed facet it suffices to try two neighboring vertices. -/
lemma pk (x y : ℤ) {j : Fin 12} (i : Fin 12) (a b : ℤ) (k : Fin 12) (c d : ℤ)
    (e : (j,i,a,b) ∈ E ∧ (j ≠ i ∨ a ≠ 0 ∨ b ≠ 0) := by decide)
    (f : (j,k,c,d) ∈ E ∧ (j ≠ k ∨ c ≠ 0 ∨ d ≠ 0) := by decide)
    (h : D (x+a,y+b,i) ≤ D (x,y,j)-1 ∨ D (x+c,y+d,k) ≤ D (x,y,j)-1 := by
      simp only [bdD]
      rw [hk]
      simp only [c0,c1,c2,c3,c4,c5] at *
      omega) :
    ∃ u, G.Adj u (x,y,j) ∧ D u ≤ D (x,y,j)-1 := by
  rcases h with h | h
  · exact ⟨_, q9a x y j i a b e.1 e.2, h⟩
  · exact ⟨_, q9a x y j k c d f.1 f.2, h⟩

lemma exists_parent (v : Vx) (hv : v ≠ v0) :
    ∃ u, G.Adj u v ∧ D u ≤ D v - 1 := by
  rcases v with ⟨x, y, j⟩
  have hself := (bdD (x, y, j) (D (x, y, j))).1 le_rfl
  have hd : 0 < D (x,y,j) := lt_of_le_of_ne (D_nonneg _) (λ h ↦ hv (D_eq_zero_imp _ h.symm))
  by_cases hk : D (x,y,j) = -12*y+c2 j
  · fin_cases j
    · exact pk x y 2 (-1) 0 2 0 0
    · exact pk x y 0 1 1 0 1 1
    · exact pk x y 4 0 0 4 0 0
    · exact pk x y 1 (-1) 0 1 0 0
    · exact pk x y 6 0 0 6 1 0
    · exact pk x y 3 0 0 3 0 0
    · exact pk x y 8 (-1) 0 8 0 0
    · exact pk x y 5 0 0 5 1 0
    · exact pk x y 10 0 0 10 1 0
    · exact pk x y 7 (-1) 0 7 0 0
    · exact pk x y 11 (-1) 0 11 0 0
    · exact pk x y 9 0 0 9 1 0
  by_cases hk : D (x,y,j) = 12*y+c3 j
  · fin_cases j
    · exact pk x y 1 (-1) (-1) 1 (-1) (-1)
    · exact pk x y 3 0 0 3 1 0
    · exact pk x y 0 0 0 0 1 0
    · exact pk x y 5 0 0 5 0 0
    · exact pk x y 2 0 0 2 0 0
    · exact pk x y 7 (-1) 0 7 0 0
    · exact pk x y 4 (-1) 0 4 0 0
    · exact pk x y 9 0 0 9 1 0
    · exact pk x y 6 0 0 6 1 0
    · exact pk x y 11 (-1) 0 11 0 0
    · exact pk x y 8 (-1) 0 8 0 0
    · exact pk x y 10 0 0 10 1 0
  -- If neither vertical bound is tight, a horizontal step shortens the distance.
  have e : ∀ i : Fin 12, (i,i,1,0) ∈ E ∧ (i,i,-1,0) ∈ E := by decide
  refine pk x y (j:=j) j 1 0 j (-1) 0 ⟨(e j).1,by omega⟩ ⟨(e j).2,by omega⟩ ?_
  rw [bdD,bdD]
  fin_cases j <;> simp only [c3,c4,c5,c0,c1,c2] at * <;> try omega
  have h : x ≠ 0 ∨ y ≠ 0 := by
    by_contra! h
    exact hv (by rw [h.1,h.2];rfl)
  omega

lemma exists_walk_D : ∀ n : ℕ, ∀ v : Vx, D v = n → ∃ w : G.Walk v0 v, w.length = n := by
  intro n
  induction n with
  | zero =>
    intro v hv
    have h0 : v = v0 := D_eq_zero_imp v (by simpa using hv)
    subst h0
    exact ⟨SimpleGraph.Walk.nil, rfl⟩
  | succ n ih =>
    intro v hv
    have hne : v ≠ v0 := by
      intro h; subst h; rw [D_v0] at hv; omega
    obtain ⟨u, hadj, hdu⟩ := exists_parent v hne
    have hdv : D v ≤ D u + 1 := D_adj_le hadj
    have hdu_eq : D u = n := by omega
    obtain ⟨w, hw⟩ := ih u hdu_eq
    exact ⟨w.concat hadj, by simp [hw]⟩

lemma dist_eq_D (v : Vx) : G.dist v0 v = (D v).toNat := by
  have hnn := D_nonneg v
  obtain ⟨w, hw⟩ := exists_walk_D (D v).toNat v (by omega)
  have hreach : G.Reachable v0 v := ⟨w⟩
  have hle : G.dist v0 v ≤ (D v).toNat := by
    calc G.dist v0 v ≤ w.length := SimpleGraph.dist_le w
      _ = (D v).toNat := hw
  obtain ⟨w', hw'⟩ := hreach.exists_walk_length_eq_dist
  have hge : D v ≤ w'.length := by
    have := walkD w'
    rw [D_v0, zero_add] at this
    exact this
  omega

def q9c (n : ℕ) (j : Fin 12) (y : ℤ) : ℕ :=
  if Mv y j > n then 0
  else if Mv y j = n then
    if L y j - n ≤ n - Rv y j then ((n - Rv y j) - (L y j - n) + 1).toNat else 0
  else
    if L y j - n < n - Rv y j then 2
    else if L y j - n = n - Rv y j then 1
    else 0

lemma card_slice (n : ℕ) (j : Fin 12) (y : ℤ) :
    ((iv (L y j - n) (n - Rv y j)).filter (λ x ↦ D (x, y, j) = n)).card =
      q9c n j y := by
  unfold q9c
  split_ifs with h1 h2 h3 h4 h5
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro x _
    simp only [D]
    omega
  · have hfilt : (iv (L y j - n) (n - Rv y j)).filter (λ x ↦ D (x, y, j) = n) =
        iv (L y j - n) (n - Rv y j) := by
      rw [Finset.filter_eq_self]
      intro x hx
      rw [inIv] at hx
      simp only [D]
      omega
    rw [hfilt, Int.card_Icc]
    congr 1; omega
  · have hemp : iv (L y j - n) (n - Rv y j) = ∅ := by
      rw [Finset.Icc_eq_empty_iff]; omega
    simp [hemp]
  · have hfilt : (iv (L y j - n) (n - Rv y j)).filter (λ x ↦ D (x, y, j) = n) =
        {L y j - n, n - Rv y j} := by
      ext x
      rw [inF, inIv, inA, Finset.mem_singleton]
      simp only [D]
      constructor
      · rintro ⟨⟨_, _⟩, hD⟩; omega
      · rintro (rfl | rfl) <;> refine ⟨⟨by omega, by omega⟩, by omega⟩
    rw [hfilt, Finset.card_pair (by omega)]
  · have hfilt : (iv (L y j - n) (n - Rv y j)).filter (λ x ↦ D (x, y, j) = n) =
        {L y j - n} := by
      ext x
      rw [inF, inIv, Finset.mem_singleton]
      simp only [D]
      constructor
      · rintro ⟨⟨_, _⟩, hD⟩; omega
      · rintro rfl; refine ⟨⟨by omega, by omega⟩, by omega⟩
    rw [hfilt, Finset.card_singleton]
  · have hemp : iv (L y j - n) (n - Rv y j) = ∅ := by
      rw [Finset.Icc_eq_empty_iff]; omega
    simp [hemp]

lemma lim (j : Fin 12) :
    -4 ≤ c0 j ∧ c0 j ≤ 4 ∧ -4 ≤ c1 j ∧ c1 j ≤ 4 ∧ -7 ≤ c2 j ∧ c2 j ≤ 7 := by
  fin_cases j <;> decide

def mkVert (y : ℤ) (j : Fin 12) : ℤ ↪ Vx :=
  ⟨λ x ↦ (x, y, j), λ _ _ h ↦ (Prod.mk.inj h).1⟩

lemma mkVApp (y : ℤ) (j : Fin 12) (x : ℤ) : mkVert y j x = (x, y, j) := rfl

lemma sliceA (n : ℕ) :
    a n = ∑ j : Fin 12, ∑ y ∈ iv (-((n / 12 : ℕ) : ℤ) - 1) (((n / 12 : ℕ) : ℤ) + 1), q9c n j y := by
  let Sfin : Finset (Vx) :=
    (Finset.univ : Finset (Fin 12)).biUnion λ j ↦
      (iv (-((n / 12 : ℕ) : ℤ) - 1) (((n / 12 : ℕ) : ℤ) + 1)).biUnion λ y ↦
        ((iv (L y j - n) (n - Rv y j)).filter (λ x ↦ D (x, y, j) = n)).map (mkVert y j)
  have hset : (Sfin : Set (Vx)) = {v : Vx | G.dist v0 v = n} := by
    ext ⟨x, y, j⟩
    simp only [Finset.mem_coe, Set.mem_ofPred_eq, Sfin, Finset.mem_biUnion, Finset.mem_univ,
      true_and, inIv, inM, inF, mkVApp, Prod.mk.injEq]
    rw [dist_eq_D]
    have hnn := D_nonneg (x, y, j)
    constructor
    · rintro ⟨j', y', _, x', ⟨_, hD⟩, rfl, rfl, rfl⟩
      omega
    · intro hdist
      have hD : D (x, y, j) = n := by omega
      simp only [D] at hD
      have hL : L y j - n ≤ x := by omega
      have hR : x ≤ n - Rv y j := by omega
      have hM : Mv y j ≤ n := by omega
      have hk := lim j
      have hy : -((n / 12 : ℕ) : ℤ) - 1 ≤ y ∧ y ≤ ((n / 12 : ℕ) : ℤ) + 1 := by
        simp only [Mv,c3] at hM
        omega
      exact ⟨j, y, hy, x, ⟨⟨hL, hR⟩, hD⟩, rfl, rfl, rfl⟩
  unfold a
  rw [← hset, Set.ncard_coe_finset]
  dsimp only [Sfin]
  rw [Finset.card_biUnion]
  · apply sC rfl
    intro j _
    rw [Finset.card_biUnion]
    · apply sC rfl
      intro y _
      rw [Finset.card_map, card_slice]
    · intro y1 _ y2 _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro v hv1 hv2
      simp only [inM, mkVApp] at hv1 hv2
      rcases hv1 with ⟨_, _, rfl⟩
      rcases hv2 with ⟨_, _, h⟩
      exact hne (congrArg (λ p ↦ p.2.1) h).symm
  · intro j1 _ j2 _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    simp only [Finset.mem_biUnion, inM, mkVApp] at hv1 hv2
    rcases hv1 with ⟨_, _, _, _, rfl⟩
    rcases hv2 with ⟨_, _, _, _, h⟩
    exact hne (congrArg (λ p ↦ p.2.2) h).symm

noncomputable def layer (n : ℕ) (j : Fin 12) (k : ℕ) := ∑ y ∈ iv (-(k : ℤ)) (k:ℤ), q9c n j y
noncomputable def raw (n : ℕ) := ∑ j : Fin 12, layer n j (n/12+1)

lemma ar (n : ℕ) : a n = raw n := by
  rw [sliceA]
  simp only [raw,layer,Nat.cast_add,Nat.cast_one,neg_add,sub_eq_add_neg]

lemma nextL (n j k) : layer n j (k+1) = q9c n j (-((k:ℤ)+1)) +
    (q9c n j ((k:ℤ)+1) + layer n j k) := by
  have s : iv (-((k:ℤ)+1)) ((k:ℤ)+1) =
      insert (-((k:ℤ)+1)) (insert ((k:ℤ)+1) (iv (-(k:ℤ)) (k:ℤ))) := by
    ext y;rw [inIv,inA,inA,inIv];omega
  unfold layer
  rw [Nat.cast_add,Nat.cast_one,s,Finset.sum_insert,Finset.sum_insert]
  · rw [inIv];omega
  · rw [inA,inIv];omega

-- A new extreme row has nine extra points exactly at a multiple of twelve.
def hit (v : ℤ) (k : ℕ) := if v ≤ 12*(k:ℤ) ∧ v%12 = 0 then 9 else 0

lemma jump (n k : ℕ) (j : Fin 12) (y z v : ℤ)
    (h : Mv y j = 12*((k:ℤ)+1)-v)
    (e : Mv z j = Mv y j + 12)
    (f : L z j + Rv z j = L y j + Rv y j + 15)
    (u : Mv y j ≤ n → L y j + Rv y j < 2*(n:ℤ)) :
    q9c (n+12) j z + hit (n+v) k = q9c n j y + hit (n+v) (k+1) := by
  have hh : hit (n+v) (k+1) = hit (n+v) k + if Mv y j = n then 9 else 0 := by
    unfold hit
    split_ifs <;> omega
  rw [hh]
  unfold q9c
  split_ifs <;> omega

lemma grow (n : ℕ) (hn : 24 ≤ n) (j : Fin 12) (k : ℕ) :
    layer (n+12) j (k+1) = layer n j k + 4 + hit (n+c2 j) k + hit ((n:ℤ)-c2 j) k := by
  have := lim j
  induction k with
  | zero =>
    have h (p : ℕ) (a : ℤ) (hp : 24 ≤ p) (ha : -1 ≤ a) (hb : a ≤ 1) :
        q9c p j a = 2 := by
      unfold q9c L Rv Mv c3 c4 c5
      split_ifs <;> omega
    rw [nextL]
    simp [layer,h _ _ hn (by decide : (-1:ℤ) ≤ 0) (by decide)]
    have u := h (n+12) 0 (by omega) (by decide) (by decide)
    have v := h (n+12) 1 (by omega) (by decide) (by decide)
    have w := h (n+12) (-1) (by omega) (by decide) (by decide)
    unfold hit
    split_ifs <;> omega
  | succ k ih =>
    have a := jump n k j ((k:ℤ)+1) ((k:ℤ)+1+1) (c2 j)
      (by unfold Mv c3;omega) (by unfold Mv c3;omega)
      (by unfold L Rv c4 c5;omega) (by unfold Mv L Rv c3 c4 c5;omega)
    have b := jump n k j (-((k:ℤ)+1)) (-((k:ℤ)+1+1)) (-c2 j)
      (by unfold Mv c3;omega) (by unfold Mv c3;omega)
      (by unfold L Rv c4 c5;omega) (by unfold Mv L Rv c3 c4 c5;omega)
    rw [nextL (n+12) j (k+1),nextL n j k,ih,Nat.cast_add,Nat.cast_one]
    simp only [sub_eq_add_neg] at *
    omega

def extra (r : ℕ) (j : Fin 12) : ℕ :=
  4+(if ((r:ℤ)+c2 j)%12=0 then 9 else 0)+(if ((r:ℤ)-c2 j)%12=0 then 9 else 0)

lemma a_add_P (n : ℕ) (hn : 1 ≤ n) : a (n+12) = a n + 66 := by
  rw [ar,ar]
  rcases lt_or_ge n 24 with h|h
  · exact (by decide +kernel : ∀ t < 24, 1 ≤ t → raw (t+12)=raw t+66) n h hn
  have u (j : Fin 12) : layer (n+12) j ((n+12)/12+1) =
      layer n j (n/12+1)+extra (n%12) j := by
    rw [show (n+12)/12=n/12+1 by omega,grow n h]
    have := lim j
    unfold hit extra
    split_ifs <;> omega
  have s : ∀ r < 12, (∑ j : Fin 12, extra r j) = 66 := by decide +kernel
  unfold raw
  rw [sC rfl (λ j _ ↦ u j),Finset.sum_add_distrib,s _ (by omega)]

lemma a_rec : ∀ n : ℕ, 8 < n → (a n : ℤ) = 2 * a (n - 1) - a (n - 2) - a (n - 6) + 2 * a (n - 7) - a (n - 8) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hgt
    by_cases hle : n ≤ 8 + 12
    · interval_cases n <;> simp only [ar] <;> decide +kernel
    · have hm : 8 < n - 12 := by omega
      have hih := ih (n - 12) (by omega) hm
      have hstep : ∀ k : ℕ, k ≤ 8 → (a (n - k) : ℤ) = (a (n - 12 - k) : ℤ) + 66 := by
        intro k hk
        have h1 : n - k = (n - 12 - k) + 12 := by omega
        rw [h1, a_add_P (n - 12 - k) (by omega)]
        push_cast; ring
      have h0 := hstep 0 (by omega)
      simp only [Nat.sub_zero] at h0
      have h1 := hstep 1 (by omega); have h2 := hstep 2 (by omega); have h3 := hstep 3 (by omega); have h4 := hstep 4 (by omega); have h5 := hstep 5 (by omega); have h6 := hstep 6 (by omega); have h7 := hstep 7 (by omega); have h8 := hstep 8 (by omega); 
      omega

lemma coeffMon (A : PS ℚ) (c : ℚ) (k n : ℕ) :
    coeff n (A * (C c * (X : PS ℚ) ^ k)) =
      if k ≤ n then c * coeff (n - k) A else 0 := by
  rw [mul_left_comm, coeff_C_mul, coeff_mul_X_pow']
  split_ifs <;> ring

lemma a_gf :
    PowerSeries.mk (λ n ↦ (a n : ℚ)) * (((X ^ 6 + 1) * (X - 1) ^ 2)) = (X ^ 8 + 4 * X ^ 7 + X ^ 6 - X ^ 5 + X ^ 4 - X ^ 3 + X ^ 2 + 4 * X + 1) := by
  let mon (c : ℚ) (k : ℕ) : PS ℚ := C c * X ^ k
  have hD : (((X ^ 6 + 1) * (X - 1) ^ 2) : PS ℚ) = mon 1 0 + mon (-2) 1 + mon 1 2 + mon 1 6 + mon (-2) 7 + mon 1 8 := by
    simp only [mon, map_neg, map_ofNat, map_one]; ring
  have hN : (X ^ 8 + 4 * X ^ 7 + X ^ 6 - X ^ 5 + X ^ 4 - X ^ 3 + X ^ 2 + 4 * X + 1 : PS ℚ) = mon 1 0 + mon 4 1 + mon 1 2 + mon (-1) 3 + mon 1 4 + mon (-1) 5 + mon 1 6 + mon 4 7 + mon 1 8 := by
    simp only [mon, map_neg, map_ofNat, map_one]; ring
  rw [hD, hN]
  ext n
  simp only [mon, mul_add, map_add, coeffMon, coeff_C_mul_X_pow, coeff_mk]
  by_cases hgt : 8 < n
  · have hrec := a_rec n hgt
    have hrecQ : ((a n : ℤ) : ℚ) = ((2 * a (n - 1) - a (n - 2) - a (n - 6) + 2 * a (n - 7) - a (n - 8) : ℤ) : ℚ) := by exact_mod_cast hrec
    push_cast at hrecQ
    simp (disch := omega) only [if_pos, if_neg, Nat.sub_zero]
    linarith
  · interval_cases n <;> simp only [ar] <;> decide +kernel

end P_oeis_a315697

theorem OMA.solution : type_of% @OMA.S_oeis_a315697.main :=
  ⟨P_oeis_a315697.a_gf, P_oeis_a315697.a_rec⟩
