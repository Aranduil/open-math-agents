import OMAStatements.S_mo_334613

namespace OMA.P_mo_334613

open Finset OMA.S_mo_334613

variable {V : Type*} [DecidableEq V]

omit [DecidableEq V] in
private lemma linked_edge {E : Finset (V × V)} {a b : V} (h : (a, b) ∈ E) :
    Linked E a b :=
  fun _ hP => hP a b h

omit [DecidableEq V] in
private lemma linked_mono {E F : Finset (V × V)} (h : E ⊆ F) {a b : V}
    (hab : Linked E a b) : Linked F a b :=
  fun P hP => hab P (fun x y hxy => hP x y (h hxy))

omit [DecidableEq V] in
private lemma spans_not_closed {E : Finset (V × V)} (hE : Spans E)
    {P : V → Prop} {a b : V} (ha : P a) (hb : ¬ P b) :
    ∃ e ∈ E, ¬ (P e.1 ↔ P e.2) := by
  by_contra! h
  exact hb ((hE a b P (fun x y hxy => h (x, y) hxy)).mp ha)

private lemma prim_invariants {w : V → V → ℝ} {root : V} {S : Finset V}
    {F : Finset (V × V)} (h : Prim w root S F) :
    root ∈ S ∧ (∀ e ∈ F, e.1 ∈ S ∧ e.2 ∈ S) ∧ (∀ x ∈ S, Linked F root x) := by
  induction h with
  | start => simp [Linked]
  | @step S F a b _ ha _ _ ih =>
    refine ⟨mem_insert_of_mem ih.1, ?_, ?_⟩
    · intro e he
      rcases mem_insert.mp he with rfl | he
      · exact ⟨mem_insert_of_mem ha, mem_insert_self _ _⟩
      · exact ⟨mem_insert_of_mem (ih.2.1 e he).1, mem_insert_of_mem (ih.2.1 e he).2⟩
    · intro x hx P hP
      have agree (y : V) (hy : y ∈ S) : P root ↔ P y :=
        ih.2.2 y hy P (fun u v huv => hP u v (mem_insert_of_mem huv))
      rcases mem_insert.mp hx with rfl | hx
      · exact (agree a ha).trans (hP a x (mem_insert_self _ _))
      · exact agree x hx

/-- Within the unvisited vertices, use the component of the new vertex to
locate an exchange edge with one endpoint in the visited set. -/
private lemma exchange {w : V → V → ℝ} (symm : ∀ x y, w x y = w y x)
    {root a b : V} {S : Finset V} {F E : Finset (V × V)}
    (h : Prim w root S F) (ha : a ∈ S) (hb : b ∉ S)
    (light : ∀ x ∈ S, ∀ y ∉ S, w a b ≤ w x y)
    (hE : Spans E) (hFE : F ⊆ E) :
    ∃ E', Spans E' ∧ insert (a,b) F ⊆ E' ∧ E'.card = E.card ∧ cost w E' ≤ cost w E := by
  classical
  by_cases hab : (a,b) ∈ E
  · exact ⟨E, hE, insert_subset hab hFE, rfl, le_rfl⟩
  let G := E.filter (fun e => e.1 ∉ S ∧ e.2 ∉ S)
  let C := Linked G b
  have hbC : C b := fun _ _ => Iff.rfl
  have outside {x : V} (hx : C x) : x ∉ S := by
    apply (hx (fun v => v ∉ S) ?_).mp hb
    intro u v huv
    have hh := (mem_filter.mp huv).2
    exact iff_of_true hh.1 hh.2
  obtain ⟨hr, hFS, hF⟩ := prim_invariants h
  obtain ⟨⟨u,v⟩, huv, hcross⟩ := spans_not_closed hE hbC (fun hc => outside hc hr)
  change ¬ (C u ↔ C v) at hcross
  have agreeC (x y : V) (he : (x,y) ∈ G) : C x ↔ C y := by
    have hxy := linked_edge he
    exact ⟨fun hx P hP => (hx P hP).trans (hxy P hP),
      fun hy P hP => (hy P hP).trans (hxy P hP).symm⟩
  have sides : (u ∈ S ∧ C v) ∨ (v ∈ S ∧ C u) := by
    by_cases hu : C u
    · right
      refine ⟨?_, hu⟩
      by_contra hv
      exact hcross (agreeC _ _ (mem_filter.mpr ⟨huv, outside hu, hv⟩))
    · have hv : C v := by
        by_contra hv
        exact hcross (iff_of_false hu hv)
      left
      refine ⟨?_, hv⟩
      by_contra hu'
      exact hcross (agreeC _ _ (mem_filter.mpr ⟨huv, hu', outside hv⟩))
  let D := E.erase (u,v)
  have hFD : F ⊆ D := by
    intro e he
    refine mem_erase.mpr ⟨?_, hFE he⟩
    rintro rfl
    rcases sides with hs | hs
    · exact outside hs.2 (hFS _ he).2
    · exact outside hs.2 (hFS _ he).1
  have hGD : G ⊆ D := by
    intro e he
    obtain ⟨heE, heS⟩ := mem_filter.mp he
    refine mem_erase.mpr ⟨?_, heE⟩
    rintro rfl
    rcases sides with hs | hs
    · exact heS.1 hs.1
    · exact heS.2 hs.1
  have habD : (a,b) ∉ D := fun he => hab (mem_erase.mp he).2
  refine ⟨insert (a,b) D, ?_, insert_subset (mem_insert_self _ _)
    (fun _ he => mem_insert_of_mem (hFD he)), ?_, ?_⟩
  · intro x y P hP
    apply hE x y P
    intro i j hij
    by_cases he : (i,j) = (u,v)
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
      have hPD : Closed D P := fun i j he => hP i j (mem_insert_of_mem he)
      have inS (z : V) (hz : z ∈ S) : P z ↔ P a :=
        ((linked_mono hFD (hF z hz)) P hPD).symm.trans
          ((linked_mono hFD (hF a ha)) P hPD)
      have outS (z : V) (hz : C z) : P b ↔ P z := linked_mono hGD hz P hPD
      have hPaPb := hP a b (mem_insert_self _ _)
      rcases sides with hs | hs
      · exact (inS i hs.1).trans (hPaPb.trans (outS j hs.2))
      · exact ((inS j hs.1).trans (hPaPb.trans (outS i hs.2))).symm
    · exact hP i j (mem_insert_of_mem (mem_erase.mpr ⟨he,hij⟩))
  · rw [card_insert_of_notMem habD]
    exact card_erase_add_one huv
  · have hc : w a b ≤ w u v := by
      rcases sides with hs | hs
      · exact light u hs.1 v (outside hs.2)
      · rw [symm u v]
        exact light v hs.1 u (outside hs.2)
    unfold cost
    rw [sum_insert habD, ← sum_erase_add _ _ huv]
    change w a b + (∑ e ∈ D, w e.1 e.2) ≤ (∑ e ∈ D, w e.1 e.2) + w u v
    rw [add_comm (w a b)]
    exact add_le_add_right hc _

private lemma prim_exchange {w : V → V → ℝ} (symm : ∀ x y, w x y = w y x)
    {root : V} {S : Finset V} {F : Finset (V × V)} (h : Prim w root S F)
    (E : Finset (V × V)) (hE : Spans E) :
    ∃ E', Spans E' ∧ F ⊆ E' ∧ E'.card = E.card ∧ cost w E' ≤ cost w E := by
  induction h with
  | start => exact ⟨E, hE, empty_subset _, rfl, le_rfl⟩
  | step prev ha hb light ih =>
    obtain ⟨D, hD, hFD, hcard, hcost⟩ := ih
    obtain ⟨E', hE', hFE', hcard', hcost'⟩ := exchange symm prev ha hb light hD hFD
    exact ⟨E', hE', hFE', hcard'.trans hcard, hcost'.trans hcost⟩

private lemma prim_mst [Fintype V] {w : V → V → ℝ}
    (symm : ∀ x y, w x y = w y x) {root : V} {F : Finset (V × V)}
    (h : Prim w root univ F) : MST w F := by
  constructor
  · intro x y P hP
    have hr := (prim_invariants h).2.2
    exact (hr x (mem_univ _) P hP).symm.trans (hr y (mem_univ _) P hP)
  · constructor
    · intro E hE
      obtain ⟨D, _, hFD, hcard, _⟩ := prim_exchange symm h E hE
      exact (card_le_card hFD).trans_eq hcard
    · intro E hE he
      obtain ⟨D, _, hFD, hcard, hcost⟩ := prim_exchange symm h E hE
      have : F = D := eq_of_subset_of_card_le hFD (hcard.trans he).le
      simpa only [this] using hcost


private lemma exists_prim [Fintype V] (w : V → V → ℝ) (root : V)
    (allowed : V → V → Prop)
    (cut : ∀ S : Finset V, root ∈ S → S ≠ univ →
      ∃ a ∈ S, ∃ b ∉ S, allowed a b ∧ ∀ x ∈ S, ∀ y ∉ S, w a b ≤ w x y) :
    ∃ T, Prim w root univ T ∧ ∀ e ∈ T, allowed e.1 e.2 := by
  have extend (m : ℕ) (S : Finset V) (F : Finset (V × V))
      (hm : Fintype.card V - S.card = m) (h : Prim w root S F)
      (hF : ∀ e ∈ F, allowed e.1 e.2) :
      ∃ T, Prim w root univ T ∧ ∀ e ∈ T, allowed e.1 e.2 := by
    induction m generalizing S F with
    | zero =>
      have hS : S = univ := eq_of_subset_of_card_le (subset_univ _) (by
        rw [card_univ]
        omega)
      exact ⟨F, hS ▸ h, hF⟩
    | succ m ih =>
      have hS : S ≠ univ := by
        rintro rfl
        simp at hm
      obtain ⟨a, ha, b, hb, hab, light⟩ := cut S (prim_invariants h).1 hS
      refine ih (insert b S) (insert (a,b) F) ?_ (Prim.step h ha hb light) ?_
      · rw [card_insert_of_notMem hb]
        omega
      · intro e he
        rcases mem_insert.mp he with rfl | he
        · exact hab
        · exact hF e he
  exact extend _ {root} ∅ rfl Prim.start (by simp)

private lemma light_edge [Fintype V] (w : V → V → ℝ) {root : V}
    {S : Finset V} (hr : root ∈ S) (hS : S ≠ univ) :
    ∃ a ∈ S, ∃ b ∉ S, ∀ x ∈ S, ∀ y ∉ S, w a b ≤ w x y := by
  let C := S ×ˢ Sᶜ
  have hC : C.Nonempty := by
    have hex : ∃ b, b ∉ S := by
      by_contra! h
      exact hS (eq_univ_of_forall h)
    obtain ⟨b, hb⟩ := hex
    exact ⟨(root,b), mem_product.mpr ⟨hr, mem_compl.mpr hb⟩⟩
  obtain ⟨⟨a,b⟩, hab, hmin⟩ := exists_min_image C (fun e => w e.1 e.2) hC
  obtain ⟨ha,hb⟩ := mem_product.mp hab
  exact ⟨a, ha, b, mem_compl.mp hb,
    fun x hx y hy => hmin (x,y) (mem_product.mpr ⟨hx,mem_compl.mpr hy⟩)⟩

private lemma neighbor_outside {W : Type*} [LE W] {w : V → V → W} {k : ℕ}
    {N : V → Finset V} (hN : Nearest w k N) {S : Finset V} {x : V}
    (hx : x ∈ S) (hS : S.card ≤ k) :
    ∃ y ∈ N x, y ∉ S := by
  by_contra! h
  have hsub : N x ⊆ S.erase x := by
    intro y hy
    exact mem_erase.mpr ⟨fun he => (hN x).1 (he ▸ hy), h y hy⟩
  have hc := card_le_card hsub
  rw [(hN x).2.1] at hc
  have := card_erase_add_one hx
  omega

/-- An endpoint on the smaller side of a cut lists a crossing neighbor. If a
minimum crossing edge is absent from both lists, this neighbor has equal weight. -/
private lemma kept_light_edge {n k : ℕ} {w : Fin n → Fin n → ℝ}
    (symm : ∀ x y, w x y = w y x) {N : Fin n → Finset (Fin n)}
    (hN : Nearest w k N) (hk : n / 2 ≤ k) {root : Fin n}
    {S : Finset (Fin n)} (hr : root ∈ S) (hS : S ≠ univ) :
    ∃ a ∈ S, ∃ b ∉ S, Kept N a b ∧ ∀ x ∈ S, ∀ y ∉ S, w a b ≤ w x y := by
  obtain ⟨a, ha, b, hb, light⟩ := light_edge w hr hS
  by_cases hab : Kept N a b
  · exact ⟨a, ha, b, hb, hab, light⟩
  have hba : b ∉ N a := fun h => hab (Or.inl h)
  have hab' : a ∉ N b := fun h => hab (Or.inr h)
  have hne : a ≠ b := fun h => hb (h ▸ ha)
  by_cases hc : S.card ≤ k
  · obtain ⟨y, hy, hyS⟩ := neighbor_outside hN ha hc
    exact ⟨a, ha, y, hyS, Or.inl hy,
      fun x hx z hz => ((hN a).2.2 y hy b hne.symm hba).trans (light x hx z hz)⟩
  · have hc' : (Sᶜ).card ≤ k := by
      rw [card_compl, Fintype.card_fin]
      omega
    obtain ⟨x, hx, hxS⟩ := neighbor_outside hN (mem_compl.mpr hb) hc'
    have hle : w x b ≤ w a b := by
      simpa only [symm x b, symm a b] using (hN b).2.2 x hx a hne hab'
    exact ⟨x, by simpa using hxS, b, hb, Or.inr hx,
      fun u hu v hv => hle.trans (light u hu v hv)⟩


omit [DecidableEq V] in
private lemma no_spanning_of_kept {N : V → Finset V} {P : V → Prop} {a b : V}
    (ha : P a) (hb : ¬ P b) (hN : ∀ x y, Kept N x y → (P x ↔ P y)) :
    ¬ ∃ E : Finset (V × V), Spans E ∧ ∀ e ∈ E, Kept N e.1 e.2 := by
  rintro ⟨E, hE, hkept⟩
  exact hb ((hE a b P (fun x y hxy => hN x y (hkept (x,y) hxy))).mp ha)

private lemma neighbor_stays {W : Type*} [LinearOrder W] {w : V → V → W} {k : ℕ}
    {N : V → Finset V} (hN : Nearest w k N) {B : Finset V} {x y : V}
    (hB : k < B.card) (hy : y ∈ N x)
    (light : ∀ z ∈ B, w x z < w x y) : y ∈ B := by
  by_contra hyB
  have hsub : B ⊆ (insert x (N x)).erase y := by
    intro z hz
    refine mem_erase.mpr ⟨fun h => hyB (h ▸ hz), ?_⟩
    by_cases hzx : z = x
    · exact mem_insert.mpr (Or.inl hzx)
    · apply mem_insert_of_mem
      by_contra hzN
      exact (not_lt_of_ge ((hN x).2.2 y hy z hzx hzN)) (light z hz)
  have hc := card_le_card hsub
  have hcard := card_erase_add_one (mem_insert_of_mem (b := x) hy)
  rw [card_insert_of_notMem (hN x).1, (hN x).2.1] at hcard
  omega

private lemma line_injective (l r : ℕ) : Function.Injective (@line l r) := by
  intro x y h
  rcases x with x | x <;> rcases y with y | y
  · have hxy : x.val = y.val := by simp [line] at h; exact h
    exact congrArg Sum.inl (Fin.ext hxy)
  · simp only [line] at h
    have := x.isLt
    omega
  · simp only [line] at h
    have := y.isLt
    omega
  · have hxy : x.val = y.val := by simp [line] at h; exact h
    exact congrArg Sum.inr (Fin.ext hxy)

private lemma line_separation {l r : ℕ} {x y z : TwoClouds l r}
    (hy : bank x = bank y) (hz : bank x ≠ bank z) :
    lineWeight x y < lineWeight x z := by
  have compare (a b : ℤ) (m : ℤ) (ha : -m < a ∧ a < m)
      (hb : m ≤ b ∨ b ≤ -m) : a.natAbs < b.natAbs := by
    rw [← Nat.cast_lt (α := ℤ), Int.natCast_natAbs, Int.natCast_natAbs]
    apply lt_of_lt_of_le (abs_lt.mpr ha)
    rcases hb with hb | hb
    · exact hb.trans (le_abs_self b)
    · exact (show m ≤ -b by omega).trans (neg_le_abs b)
  apply compare _ _ ((l : ℤ) + r)
  all_goals
    rcases x with x | x <;> rcases y with y | y <;> rcases z with z | z <;>
      simp [bank] at hy hz
  all_goals
    simp only [line]
    have hx := x.isLt
    have hy' := y.isLt
    have hz' := z.isLt
    omega

private lemma cloud_neighbors {k l r : ℕ} (hl : k < l) (hr : k < r)
    {N : TwoClouds l r → Finset (TwoClouds l r)} (hN : Nearest lineWeight k N)
    {x y : TwoClouds l r} (hy : y ∈ N x) : bank x = bank y := by
  by_contra hne
  rcases x with x | x
  · let B : Finset (TwoClouds l r) := univ.map Function.Embedding.inl
    have hyB : y ∈ B := neighbor_stays hN (B := B)
      (by simpa [B] using hl) hy (by
        intro z hz
        obtain ⟨z, _, rfl⟩ := mem_map.mp hz
        exact line_separation rfl hne)
    obtain ⟨y, _, rfl⟩ := mem_map.mp hyB
    exact hne rfl
  · let B : Finset (TwoClouds l r) := univ.map Function.Embedding.inr
    have hyB : y ∈ B := neighbor_stays hN (B := B)
      (by simpa [B] using hr) hy (by
        intro z hz
        obtain ⟨z, _, rfl⟩ := mem_map.mp hz
        exact line_separation rfl hne)
    obtain ⟨y, _, rfl⟩ := mem_map.mp hyB
    exact hne rfl

private lemma clouds_not_spanning {k l r : ℕ} (hl : k < l) (hr : k < r)
    {N : TwoClouds l r → Finset (TwoClouds l r)} (hN : Nearest lineWeight k N) :
    ¬ ∃ E : Finset (TwoClouds l r × TwoClouds l r), Spans E ∧
      ∀ e ∈ E, Kept N e.1 e.2 := by
  apply no_spanning_of_kept (P := fun x => bank x = false)
    (a := Sum.inl ⟨0, by omega⟩) (b := Sum.inr ⟨0, by omega⟩) rfl (by simp [bank])
  intro x y hxy
  have h : bank x = bank y := hxy.elim (cloud_neighbors hl hr hN)
    (fun hx => (cloud_neighbors hl hr hN hx).symm)
  rw [h]

namespace Collinear

open Fourteen

private lemma initial_zero : initial 0 = {0} := by decide
private lemma path_zero : path 0 = ∅ := by decide
private lemma initial_full : initial 13 = univ := by decide

private lemma initial_succ (j : Fin 13) :
    insert (upper j) (initial j.val) = initial (j.val + 1) := by
  ext a
  simp only [mem_insert, initial, mem_filter, mem_univ, true_and, Fin.ext_iff, upper]
  omega

private lemma path_succ (j : Fin 13) :
    insert (lower j, upper j) (path j.val) = path (j.val + 1) := by
  ext e
  rcases e with ⟨a,b⟩
  simp only [mem_insert, path, mem_filter, mem_univ, true_and, Prod.mk.injEq,
    Fin.ext_iff, lower, upper]
  omega

private lemma position_mono {x y : Fourteen.V} (h : x.val ≤ y.val) :
    position x ≤ position y := by
  by_cases hx : x.val < 7 <;> by_cases hy : y.val < 7 <;>
    simp only [position, hx, hy, if_true, if_false] <;> omega

private lemma path_light (j : Fin 13) (x : Fourteen.V) (hx : x ∈ initial j.val)
    (y : Fourteen.V) (hy : y ∉ initial j.val) : w (lower j) (upper j) ≤ w x y := by
  simp only [initial, mem_filter, mem_univ, true_and] at hx hy
  have hleft : position x ≤ position (lower j) := position_mono hx
  have hgap : position (lower j) ≤ position (upper j) :=
    position_mono (Nat.le_succ j.val)
  have hright : position (upper j) ≤ position y :=
    position_mono (Nat.succ_le_of_lt (Nat.lt_of_not_ge hy))
  unfold w
  exact_mod_cast (show d (lower j) (upper j) ≤ d x y by
    unfold d
    rw [Nat.dist_eq_sub_of_le hgap, Nat.dist_eq_sub_of_le
      (hleft.trans (hgap.trans hright))]
    exact tsub_le_tsub hright hleft)

private lemma path_prim (j : ℕ) (hj : j ≤ 13) : Prim w 0 (initial j) (path j) := by
  induction j with
  | zero => rw [initial_zero, path_zero]; exact Prim.start
  | succ j ih =>
    let i : Fin 13 := ⟨j, by omega⟩
    have ha : lower i ∈ initial j := by simp [lower, initial, i]
    have hb : upper i ∉ initial j := by simp [upper, initial, i]
    rw [← initial_succ i, ← path_succ i]
    exact Prim.step (ih (by omega)) ha hb (path_light i)

private lemma path_mst : MST w (path 13) := by
  refine prim_mst (root := 0) ?_ ?_
  · intro x y
    simp [w, d, Nat.dist_comm]
  · simpa only [initial_full] using path_prim 13 (by decide)

private lemma path_degree : ∀ v : Fourteen.V, (univ.filter (fun u : Fourteen.V =>
    (v,u) ∈ path 13 ∨ (u,v) ∈ path 13)).card ≤ 2 := by decide

private lemma six_nearest : Nearest d 6 six := by
  unfold Nearest
  decide

private lemma six_not_spanning : ¬ ∃ E : Finset (Fourteen.V × Fourteen.V),
    Spans E ∧ ∀ e ∈ E, Kept six e.1 e.2 := by
  apply no_spanning_of_kept (P := fun x => x.val < 7)
    (a := (0 : Fourteen.V)) (b := (7 : Fourteen.V)) (by decide) (by decide)
  intro x y hxy
  rcases hxy with h | h
  · exact (mem_filter.mp h).2.2
  · exact (mem_filter.mp h).2.2.symm

end Collinear

end OMA.P_mo_334613

open OMA.S_mo_334613 OMA.P_mo_334613 in
theorem OMA.solution : type_of% @OMA.S_mo_334613.main := by
  refine ⟨?_, ?_, ?_, Collinear.path_mst, Collinear.path_degree,
    Collinear.six_nearest, Collinear.six_not_spanning⟩
  · intro n root w symm
    obtain ⟨T, hT, _⟩ := exists_prim w root (fun _ _ => True) (by
      intro S hr hS
      obtain ⟨a, ha, b, hb, light⟩ := light_edge w hr hS
      exact ⟨a, ha, b, hb, trivial, light⟩)
    exact ⟨T, hT, prim_mst symm hT⟩
  · intro n root w symm k N hN hk
    obtain ⟨T, hT, hkept⟩ := exists_prim w root (Kept N)
      (fun _ hr hS => kept_light_edge symm hN hk hr hS)
    exact ⟨T, prim_mst symm hT, hkept⟩
  · intro k l r hl hr
    exact ⟨line_injective l r, fun _ hN => clouds_not_spanning hl hr hN⟩
