import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1
import Mathlib

/-! Classify M8 and partition the B7 atlas into four groups. -/

namespace OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1

open Finset SimpleGraph


/-- Start of column j in the graph6 edge order. -/
private def column (j : Nat) : Nat := j*(j-1)/2

private theorem column_succ (j : Nat) : column (j+1) = column j + j := by
  cases j with
  | zero => decide
  | succ j =>
    change (j+1+1)*(j+1)/2 = (j+1)*j/2+(j+1)
    have h : (j+1+1)*(j+1) = (j+1)*j+2*(j+1) := by ring
    rw [h]
    omega

private theorem column_mono : Monotone column := by
  apply monotone_nat_of_le_succ
  intro j
  rw [column_succ]
  omega

/-- The bit at `j*(j-1)/2+i` encodes edge `(i,j)` for `i<j`. -/
private def graphOfMask (n word : Nat) : SimpleGraph (Fin n) where
  Adj i j := i ≠ j ∧ word.testBit (column (max i.val j.val) + min i.val j.val) = true
  symm := ⟨fun i j h => ⟨h.1.symm,by simpa only [max_comm j.val i.val,min_comm j.val i.val] using h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

local instance (n word : Nat) : DecidableRel (graphOfMask n word).Adj := by
  intro i j
  change Decidable (i ≠ j ∧ word.testBit (column (max i.val j.val) + min i.val j.val) = true)
  infer_instance

private theorem adj_graphOfMask_of_lt {n word : Nat} {i j : Fin n} (h : i < j) :
    (graphOfMask n word).Adj i j ↔ word.testBit (column j.val+i.val) = true := by
  have le : i.val ≤ j.val := h.le
  simp [graphOfMask,h.ne,max_eq_right le,min_eq_left le]

/-- Append a graph6 column with the new vertex at the last position. -/
private def extendWord (n word mask : Nat) : Nat := (word % 2^(column n)) ||| (mask <<< column n)

@[simp] private theorem adj_extend_last {n word mask : Nat} (i : Fin n) :
    (graphOfMask (n+1) (extendWord n word mask)).Adj i.castSucc (Fin.last n) ↔
      mask.testBit i.val = true := by
  rw [adj_graphOfMask_of_lt (Fin.castSucc_lt_last i)]
  change (extendWord n word mask).testBit (column n+i.val) = true ↔ _
  have hlo : column n ≤ column n + i.val := Nat.le_add_right ..
  have hd : column n + i.val - column n = i.val := by omega
  simp [extendWord,hlo,not_lt.mpr hlo,hd]

@[simp] private theorem adj_extend_old {n word mask : Nat} (i j : Fin n) :
    (graphOfMask (n+1) (extendWord n word mask)).Adj i.castSucc j.castSucc ↔
      (graphOfMask n word).Adj i j := by
  have ordered {a b : Fin n} (hab : a < b) :
      (graphOfMask (n+1) (extendWord n word mask)).Adj a.castSucc b.castSucc ↔
        (graphOfMask n word).Adj a b := by
    have le : column (b.val+1) ≤ column n := column_mono b.isLt
    rw [column_succ] at le
    have hab' : a.val < b.val := hab
    have low : column b.val+a.val < column n := by omega
    rw [adj_graphOfMask_of_lt (show a.castSucc < b.castSucc from hab),adj_graphOfMask_of_lt hab]
    change (extendWord n word mask).testBit (column b.val+a.val) = true ↔ _
    simp [extendWord,low,not_le.mpr low]
  rcases lt_trichotomy i j with h | rfl | h
  · exact ordered h
  · simp
  · exact ((graphOfMask (n+1) (extendWord n word mask)).adj_comm i.castSucc j.castSucc).trans
      ((ordered h).trans ((graphOfMask n word).adj_comm j i))

private def encodeMask : (n : Nat) → (Fin n → Bool) → Nat
  | 0, _ => 0
  | n+1, f => encodeMask n (fun i => f i.castSucc) ||| (if f (Fin.last n) then 2^n else 0)

private theorem encodeMask_lt (n : Nat) (f : Fin n → Bool) : encodeMask n f < 2^n := by
  induction n with
  | zero => simp [encodeMask]
  | succ n ih =>
    rw [encodeMask]
    have h : 2^n < 2^(n+1) := by rw [pow_succ]; have := Nat.two_pow_pos n; omega
    apply Nat.or_lt_two_pow ((ih _).trans h)
    split
    · exact h
    · exact Nat.two_pow_pos _

private theorem encodeMask_bit {n : Nat} (f : Fin n → Bool) (i : Fin n) :
    (encodeMask n f).testBit i.val = f i := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    refine Fin.lastCases ?_ (fun j => ?_) i
    · have clear : (encodeMask n (fun j => f j.castSucc)).testBit n = false :=
        Nat.testBit_lt_two_pow (encodeMask_lt n _)
      rw [encodeMask,Fin.val_last,Nat.testBit_or,clear,Bool.false_or]
      split <;> simp_all [Nat.testBit_two_pow_self]
    · rw [encodeMask,Fin.val_castSucc,Nat.testBit_or,ih]
      split <;> simp_all [Nat.testBit_two_pow_of_ne (Nat.ne_of_gt j.isLt)]

/-- Extend a permutation of the old vertices by fixing the last vertex. -/
private def extendEquiv {n : Nat} (e : Fin n ≃ Fin n) : Fin (n+1) ≃ Fin (n+1) where
  toFun := Fin.snoc (fun i => (e i).castSucc) (Fin.last n)
  invFun := Fin.snoc (fun i => (e.symm i).castSucc) (Fin.last n)
  left_inv i := by refine Fin.lastCases ?_ (fun j => ?_) i <;> simp
  right_inv i := by refine Fin.lastCases ?_ (fun j => ?_) i <;> simp

@[simp] private theorem extendEquiv_last {n : Nat} (e : Fin n ≃ Fin n) :
    extendEquiv e (Fin.last n) = Fin.last n := by simp [extendEquiv]

@[simp] private theorem extendEquiv_castSucc {n : Nat} (e : Fin n ≃ Fin n) (i : Fin n) :
    extendEquiv e i.castSucc = (e i).castSucc := by simp [extendEquiv]

/-- Triangle-free and without an independent set of size four. -/
private def Valid (k : Nat) {α : Type*} (G : SimpleGraph α) : Prop := G.CliqueFree k ∧ Gᶜ.CliqueFree 4

private theorem valid_of_embedding {k : Nat} {α β : Type*} {G : SimpleGraph α} {H : SimpleGraph β}
    (e : G ↪g H) (h : Valid k H) : Valid k G :=
  ⟨h.1.comap e.isContained,h.2.comap (SimpleGraph.Embedding.complEquiv e).isContained⟩

private theorem cliqueFree_iff_checks {n : Nat} (G : SimpleGraph (Fin n)) (k : Nat) :
    G.CliqueFree k ↔ ∀ s ∈ (univ : Finset (Fin n)).powersetCard k, ¬ G.IsClique (s : Set (Fin n)) := by
  constructor
  · intro h s hs hc
    exact h s ⟨hc,(mem_powersetCard.mp hs).2⟩
  · intro h s hs
    exact h s (mem_powersetCard.mpr ⟨subset_univ _,hs.card_eq⟩) hs.isClique

private def decidableCliqueFree {n : Nat} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (k : Nat) : Decidable (G.CliqueFree k) :=
  decidable_of_iff' _ (cliqueFree_iff_checks G k)

/-- The atlas contains a graph isomorphic to each valid graph of this order. -/
private def Covers (k n : Nat) (atlas : List Nat) : Prop :=
  ∀ G : SimpleGraph (Fin n), Valid k G → ∃ word ∈ atlas, Nonempty (graphOfMask n word ≃g G)

/-- Every graph on no vertices is represented by the zero word. -/
private theorem covers_zero (k : Nat) : Covers k 0 [0] := by
  intro G _
  have eq : G = graphOfMask 0 0 := by ext i; exact Fin.elim0 i
  subst G
  exact ⟨0,by simp,⟨SimpleGraph.Iso.refl⟩⟩

/-- A smaller atlas and a finite extension certificate imply atlas completeness
at the next order. The relabeling fixes the last vertex. -/
private theorem covers_succ {k n : Nat} {atlas next : List Nat} (covered : Covers k n atlas)
    (step : ∀ word ∈ atlas, ∀ mask < 2^n,
      Valid k (graphOfMask (n+1) (extendWord n word mask)) →
        ∃ target ∈ next, Nonempty (graphOfMask (n+1) target ≃g
          graphOfMask (n+1) (extendWord n word mask))) : Covers k (n+1) next := by
  classical
  intro G hG
  let H : SimpleGraph (Fin n) := G.comap Fin.castSucc
  have hH : Valid k H := valid_of_embedding (SimpleGraph.Embedding.comap Fin.castSuccEmb G) hG
  obtain ⟨word,hw,⟨e⟩⟩ := covered H hH
  let flags (i : Fin n) : Bool := decide (G.Adj (e i).castSucc (Fin.last n))
  let mask := encodeMask n flags
  let E := graphOfMask (n+1) (extendWord n word mask)
  have last (i : Fin n) : G.Adj (e i).castSucc (Fin.last n) ↔ E.Adj i.castSucc (Fin.last n) := by
    change _ ↔ (graphOfMask (n+1) (extendWord n word mask)).Adj _ _
    rw [adj_extend_last, encodeMask_bit flags i]
    simp only [flags, decide_eq_true_eq]
  have relabel : E ≃g G := by
    refine ⟨extendEquiv e.toEquiv,?_⟩
    intro a b
    refine Fin.lastCases ?_ (fun i => ?_) a
    · refine Fin.lastCases ?_ (fun j => ?_) b
      · simp
      · simp only [extendEquiv_last,extendEquiv_castSucc,RelIso.coe_fn_toEquiv]
        exact (G.adj_comm (Fin.last n) (e j).castSucc).trans
          ((last j).trans (E.adj_comm j.castSucc (Fin.last n)))
    · refine Fin.lastCases ?_ (fun j => ?_) b
      · simpa only [extendEquiv_last,extendEquiv_castSucc,RelIso.coe_fn_toEquiv] using last i
      · simp only [extendEquiv_castSucc]
        exact (e.map_adj_iff (v := i) (w := j)).trans (adj_extend_old i j).symm
  obtain ⟨target,ht,⟨e'⟩⟩ := step word hw mask (encodeMask_lt n flags)
    (valid_of_embedding relabel.toEmbedding hG)
  exact ⟨target,ht,⟨relabel.comp e'⟩⟩

private def atlas3 : Nat → List Nat
  | 0 => [0]
  | 1 => [0]
  | 2 => [0, 1]
  | 3 => [0, 4, 6]
  | 4 => [32, 48, 56, 12, 44, 30]
  | 5 => [160, 672, 432, 224, 736, 368, 496, 504, 236]
  | 6 => [6816, 1184, 17568, 25760, 5792, 22176, 7840, 1456, 17840, 26032, 7904, 3440, 7536, 7664, 7672]
  | 7 => [39584, 1088160, 1612448, 255136, 104096, 120480, 382624, 237216, 255408]
  | 8 => [11836064, 45390496, 15062688]
  | _ => []
private def atlas4 : Nat → List Nat
  | 0 => [0]
  | 1 => [0]
  | 2 => [0, 1]
  | 3 => [0, 4, 6, 7]
  | 4 => [32, 48, 52, 56, 12, 44, 60, 30, 62]
  | 5 => [800, 160, 672, 928, 432, 944, 224, 736, 992, 368, 880, 496, 1008, 116, 628, 884, 504, 1016, 972, 236, 748, 1004, 508, 990]
  | 6 => [2848, 19232, 27424, 30880, 6816, 23200, 31392, 15264, 31152, 3872, 20256, 28448, 1184, 17568, 25760, 26272, 13472, 29856, 5792, 22176, 13984, 30368, 14240, 31904, 7840, 24224, 32416, 4000, 20384, 12192, 28576, 16288, 1456, 17840, 26032, 1968, 18352, 26544, 21936, 30128, 6064, 22448, 32176, 8112, 24496, 15584, 31968, 7904, 24288, 16096, 32480, 16352, 3440, 19824, 28016, 28528, 7536, 23920, 32112, 8048, 24432, 7664, 24048, 15856, 32240, 16368, 17524, 25716, 26228, 22132, 30324, 7796, 24180, 12148, 28532, 7672, 24056, 32248, 16332, 31980, 7916, 24300, 16364, 16350]
  | 7 => [35616, 101152, 166688, 232224, 428832, 494368, 1116960, 1149728, 1248032, 1280800, 1510176, 1542944, 117536, 183072, 248608, 445216, 477984, 510752, 576288, 641824, 707360, 772896, 1166112, 1231648, 1264416, 1297184, 1493792, 1526560, 1559328, 1624864, 1690400, 1755936, 1788704, 1821472, 125728, 256800, 387872, 453408, 486176, 518944, 846624, 912160, 1174304, 1305376, 1436448, 1501984, 1534752, 1567520, 63648, 129184, 260256, 456864, 522400, 1013920, 1046688, 1112224, 1177760, 1308832, 39584, 105120, 236192, 432800, 498336, 891552, 1022624, 2038432, 2071200, 55968, 121504, 187040, 252576, 449184, 481952, 514720, 580256, 645792, 711328, 776864, 842400, 907936, 973472, 1006240, 1039008, 1628832, 1759904, 2022048, 64160, 129696, 260768, 326304, 391840, 457376, 522912, 850592, 916128, 1014432, 1047200, 1112736, 1178272, 1309344, 1374880, 1440416, 48032, 113568, 179104, 244640, 441248, 506784, 572320, 637856, 703392, 768928, 1620896, 1686432, 1751968, 1817504, 63920, 129456, 260528, 391600, 522672, 1014192, 1046960, 1112496, 1178032, 1309104, 102176, 233248, 495392, 1150752, 1281824, 1543968, 249632, 511776, 642848, 773920, 1298208, 1560352, 1691424, 1822496, 519968, 913184, 1568544, 2065568, 509088, 1033376, 2081952, 255136, 517280, 1041568, 1303712, 1565856, 2090144, 255648, 517792, 1042080, 636064, 767136, 1029280, 1684640, 1815712, 521376, 783520, 1045664, 1832096, 104096, 235168, 497312, 628384, 759456, 890528, 1021600, 1676960, 1808032, 2070176, 251552, 513696, 775840, 906912, 1037984, 1693344, 1824416, 2086560, 243360, 505504, 636576, 767648, 898720, 1029792, 1291936, 1685152, 1816224, 1947296, 259744, 521888, 784032, 915104, 1046176, 1308320, 1832608, 112544, 243616, 505760, 636832, 767904, 1685408, 1816480, 1047712, 237216, 499360, 1023648, 1285792, 1547936, 2072224, 515744, 777888, 1040032, 1564320, 1048224, 233376, 495520, 626592, 757664, 1150880, 1281952, 1544096, 1675168, 1806240, 249760, 511904, 642976, 774048, 1298336, 1560480, 241568, 372640, 503712, 765856, 896928, 1290144, 1421216, 1552288, 1814432, 1945504, 520096, 782240, 913312, 1568672, 507808, 2065840, 509360, 771504, 1033648, 1557936, 1820080, 2082224, 255408, 517552, 1041840, 1303984, 1566128, 2090416, 1279920, 1542064, 509872, 1296304, 1558448, 1820592, 255920, 518064, 1304496, 1566640, 382384, 447920, 513456, 775600, 1037744, 1430960, 1496496, 1562032, 521648, 914864, 980400, 1045936, 1963440, 366512, 497584, 1152944, 1218480, 1284016, 1415088, 1480624, 1546160, 251824, 382896, 513968, 645040, 776112, 1300400, 1431472, 1497008, 1562544, 1693616, 1047984, 237488, 499632, 1286064, 1548208, 516016, 778160, 1564592, 1031392, 1047776, 499424, 1023712, 2072288, 515808, 1040096, 507616, 1031904, 1048288, 507872, 2067824, 511344, 1035632, 257392, 519536, 1043824, 1305968, 257904, 520048, 2071920, 515440, 1039728, 1564016, 1047920, 499568, 1286000, 1548144, 515952, 778096, 1564528, 2072048, 515568, 1039856, 507376, 1031664, 1048048, 507888, 779380, 779892, 906868, 783988, 915060, 765812, 1814388, 2072056, 515576, 1039864, 1048056, 1047788, 515820]
  | _ => []
private def atlas (k n : Nat) : List Nat := if k = 3 then atlas3 n else atlas4 n

private def Coverage : Prop := Covers 3 8 (atlas 3 8) ∧ Covers 4 7 (atlas 4 7)

lemma filter_card_eq_of_equiv
    (σ : Fin 24 ≃ Fin 24) {S : Finset (Fin 24)} (hS : ∀ x, σ x ∈ S ↔ x ∈ S)
    {p q : Fin 24 → Prop} [DecidablePred p] [DecidablePred q]
    (hpq : ∀ x ∈ S, (p x ↔ q (σ x))) :
    (S.filter p).card = (S.filter q).card := by
  refine Finset.card_bij (fun x _ => σ x) ?_ ?_ ?_
  · intro x hx
    rw [Finset.mem_filter] at hx ⊢
    exact ⟨(hS x).mpr hx.1, (hpq x hx.1).mp hx.2⟩
  · intro x _ y _ hxy
    exact σ.injective hxy
  · intro y hy
    rw [Finset.mem_filter] at hy
    refine ⟨σ.symm y, Finset.mem_filter.mpr ⟨(hS (σ.symm y)).mp (by simpa using hy.1), ?_⟩, by simp⟩
    exact (hpq (σ.symm y) ((hS (σ.symm y)).mp (by simpa using hy.1))).mpr (by simpa using hy.2)

lemma degree_comap {G : SimpleGraph (Fin 24)} [DecidableRel G.Adj]
    (σ : Fin 24 ≃ Fin 24) (v : Fin 24) :
    let G' := G.comap σ
    letI : DecidableRel G'.Adj := inferInstance
    G'.degree v = G.degree (σ v) := by
  intro G'
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
  refine Finset.card_bij (fun x _ => σ x) ?_ ?_ ?_
  · intro x hx
    rw [SimpleGraph.mem_neighborFinset] at hx ⊢
    exact hx
  · intro x _ y _ hxy
    exact σ.injective hxy
  · intro y hy
    rw [SimpleGraph.mem_neighborFinset] at hy
    exact ⟨σ.symm y, (SimpleGraph.mem_neighborFinset _ _ _).mpr (by simpa [G'] using hy), by simp⟩

lemma isNClique_comap {α β : Type*} {G : SimpleGraph β} (f : α ↪ β) {k : ℕ} {S : Finset α}
    (h : (G.comap f).IsNClique k S) : G.IsNClique k (S.map f) := by
  refine ⟨fun x hx y hy hxy => ?_, by rw [Finset.card_map]; exact h.2⟩
  obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hx
  obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp hy
  exact h.1 ha hb (fun hab => hxy (congrArg f hab))

lemma isNClique_compl_comap {α β : Type*} {G : SimpleGraph β} (f : α ↪ β) {k : ℕ} {S : Finset α}
    (h : (G.comap f)ᶜ.IsNClique k S) : Gᶜ.IsNClique k (S.map f) := by
  refine ⟨fun x hx y hy hxy => ?_, by rw [Finset.card_map]; exact h.2⟩
  obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hx
  obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp hy
  have hne : a ≠ b := fun hab => hxy (congrArg f hab)
  have hadj := h.1 ha hb hne
  rw [SimpleGraph.compl_adj] at hadj ⊢
  exact ⟨hxy, hadj.2⟩

private def mVertex (i : Fin 8) : Fin 24 := ⟨2 + i.val, by omega⟩
private def aVertex (i : Fin 7) : Fin 24 := ⟨10 + i.val, by omega⟩
private def bVertex (i : Fin 7) : Fin 24 := ⟨17 + i.val, by omega⟩

private def mEmb : Fin 8 ↪ Fin 24 :=
  ⟨mVertex, fun i j h => Fin.ext (by have := congrArg Fin.val h; simp only [mVertex] at this; omega)⟩
private def bEmb : Fin 7 ↪ Fin 24 :=
  ⟨bVertex, fun i j h => Fin.ext (by have := congrArg Fin.val h; simp only [bVertex] at this; omega)⟩

private def blockSum : (Fin 2 ⊕ (Fin 8 ⊕ (Fin 7 ⊕ Fin 7))) ≃ Fin 24 :=
  ((Equiv.refl (Fin 2)).sumCongr
    (((Equiv.refl (Fin 8)).sumCongr (finSumFinEquiv : Fin 7 ⊕ Fin 7 ≃ Fin 14)).trans
      (finSumFinEquiv : Fin 8 ⊕ Fin 14 ≃ Fin 22))).trans finSumFinEquiv

private def permBlocks (p : Equiv.Perm (Fin 8)) (q : Equiv.Perm (Fin 7)) : Equiv.Perm (Fin 24) :=
  blockSum.symm.trans (((Equiv.refl (Fin 2)).sumCongr
    (p.sumCongr ((Equiv.refl (Fin 7)).sumCongr q))).trans blockSum)

@[simp] private theorem permBlocks_0 (p q) : permBlocks p q 0 = 0 := by
  change permBlocks p q (blockSum (.inl 0)) = blockSum (.inl 0)
  simp [permBlocks]

@[simp] private theorem permBlocks_1 (p q) : permBlocks p q 1 = 1 := by
  change permBlocks p q (blockSum (.inl 1)) = blockSum (.inl 1)
  simp [permBlocks]

@[simp] private theorem permBlocks_m (p q) (i : Fin 8) :
    permBlocks p q (mVertex i) = mVertex (p i) := by
  have hv (j : Fin 8) : blockSum (.inr (.inl j)) = mVertex j := by
    apply Fin.ext
    rfl
  rw [← hv i, ← hv (p i)]
  simp [permBlocks]

@[simp] private theorem permBlocks_a (p q) (i : Fin 7) :
    permBlocks p q (aVertex i) = aVertex i := by
  have hv : blockSum (.inr (.inr (.inl i))) = aVertex i := by
    apply Fin.ext
    change 2 + (8 + i.val) = 10 + i.val
    omega
  rw [← hv]
  simp [permBlocks]

@[simp] private theorem permBlocks_b (p q) (i : Fin 7) :
    permBlocks p q (bVertex i) = bVertex (q i) := by
  have hv (j : Fin 7) : blockSum (.inr (.inr (.inr j))) = bVertex j := by
    apply Fin.ext
    change 2 + (8 + (7 + j.val)) = 17 + j.val
    omega
  rw [← hv i, ← hv (q i)]
  simp [permBlocks]

private theorem blocks (v : Fin 24) :
    v = 0 ∨ v = 1 ∨ (∃ i, v = mVertex i) ∨
      (∃ i, v = aVertex i) ∨ ∃ i, v = bVertex i := by
  by_cases h : v.val < 2
  · 
    by_cases h0 : v.val = 0
    · exact Or.inl (Fin.ext h0)
    · exact Or.inr (Or.inl (Fin.ext (by omega)))
  · right
    right
    by_cases hm : v.val < 10
    · exact Or.inl ⟨⟨v.val - 2, by omega⟩, Fin.ext (by simp [mVertex]; omega)⟩
    · right
      by_cases ha : v.val < 17
      · exact Or.inl ⟨⟨v.val - 10, by omega⟩, Fin.ext (by simp [aVertex]; omega)⟩
      · exact Or.inr ⟨⟨v.val - 17, by omega⟩, Fin.ext (by simp [bVertex]; omega)⟩

private def inL : Finset (Fin 24) := univ.filter (fun v => v.val < 10)
private def inM : Finset (Fin 24) := univ.filter (fun v => 2 ≤ v.val ∧ v.val < 10)
private def inR : Finset (Fin 24) := univ.filter (fun v => 10 ≤ v.val)

private theorem preserves (p q) (v : Fin 24) :
    (permBlocks p q v ∈ inL ↔ v ∈ inL) ∧
    (permBlocks p q v ∈ inM ↔ v ∈ inM) ∧
    (permBlocks p q v ∈ inR ↔ v ∈ inR) := by
  rcases blocks v with rfl | rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩ <;>
    simp only [permBlocks_0, permBlocks_1, permBlocks_m, permBlocks_a, permBlocks_b] <;>
    simp only [
      inL, inM, inR, mem_filter, mem_univ, true_and, mVertex, aVertex, bVertex] <;> omega

private theorem m_mem (i : Fin 8) : mVertex i ∈ inM := by simp [mVertex, inM]; omega
private theorem m_l (i : Fin 8) : mVertex i ∈ inL := by simp [mVertex, inL]; omega
private theorem b_r (i : Fin 7) : bVertex i ∈ inR := by simp [bVertex, inR]; omega

private theorem m_image : univ.map mEmb = inM := by
  ext x
  simp only [mem_map, mem_univ, true_and, inM, mem_filter]
  constructor
  · rintro ⟨i, rfl⟩
    exact mem_filter.mp (m_mem i) |>.2
  · intro h
    exact ⟨⟨x.val - 2, by omega⟩, Fin.ext (by change 2 + (x.val - 2) = x.val; omega)⟩

private def mWord : Nat := 45390496

private def Case (a b : Nat) : Prop :=
  ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj],
  G.CliqueFree 4 → Gᶜ.CliqueFree 5 →
  let L := univ.filter (fun v : Fin 24 => v.val < 10)
  let M8 := univ.filter (fun v : Fin 24 => 2 ≤ v.val ∧ v.val < 10)
  let R := univ.filter (fun v : Fin 24 => 10 ≤ v.val)
  (∀ S ⊆ L, ¬ G.IsNClique 3 S) → (∀ S ⊆ R, ¬ Gᶜ.IsNClique 4 S) →
  G.Adj 0 1 → (∀ x ∈ M8, ¬ G.Adj 0 x) →
  (∀ v ∈ L, 1 ≤ (L.filter (G.Adj v)).card ∧ (L.filter (G.Adj v)).card ≤ 4) →
  (R.filter (G.Adj 0)).card = 7 →
  (∀ v ∈ L, (R.filter (G.Adj v)).card ≤ 8 ∧ 7 ≤ G.degree v) →
  (∀ x ∈ M8, 2 ≤ (M8.filter (G.Adj x)).card ∧ (M8.filter (G.Adj x)).card ≤ 3) →
  (∑ x ∈ M8, (M8.filter (G.Adj x)).card) = 22 →
  (∀ u ∈ R, 5 ≤ (R.filter (G.Adj u)).card ∧ (R.filter (G.Adj u)).card ≤ 8) →
  (∀ u ∈ R, 2 ≤ (L.filter (G.Adj u)).card ∧ (L.filter (G.Adj u)).card ≤ 8 ∧ 7 ≤ G.degree u ∧ G.degree u ≤ 13) →
  (R.filter (fun u => G.Adj 0 u ∧ G.Adj 1 u)).card ≤ 3 →
  (∃ x ∈ M8, 8 ≤ (R.filter (fun u => G.Adj 0 u ∨ G.Adj x u)).card) →
  (∀ i : Fin 7, G.Adj 0 ⟨10 + i.val, by omega⟩) →
  (∀ j : Fin 7, ¬ G.Adj 0 ⟨17 + j.val, by omega⟩) →
  (∀ i j : Fin 7, i < j → (G.Adj ⟨10 + i.val, by omega⟩ ⟨10 + j.val, by omega⟩ ↔ a.testBit (j.val*(j.val-1)/2+i.val) = true)) →
  (∀ i j : Fin 8, i < j → (G.Adj (mVertex i) (mVertex j) ↔
    mWord.testBit (column j.val + i.val) = true)) →
  (∀ i j : Fin 7, i < j → (G.Adj (bVertex i) (bVertex j) ↔
    b.testBit (column j.val + i.val) = true)) →
  False


private def bGroup1 : List Nat :=
  [35616, 101152, 166688, 232224, 428832, 494368, 1116960, 1149728, 1248032, 1280800, 1510176, 1542944, 117536, 183072, 248608, 445216, 477984, 510752, 576288, 641824, 707360, 772896, 1166112, 1231648, 1264416, 1297184, 1493792, 1526560, 1559328, 1624864, 1690400, 1755936, 1788704, 1821472, 125728, 256800, 387872, 453408, 486176, 518944, 846624, 912160, 1174304, 1305376, 1436448, 1501984, 1534752, 1567520, 63648, 129184, 260256, 456864, 522400, 1013920, 1046688, 1112224, 1177760, 1308832, 39584, 105120, 236192, 432800, 498336, 891552, 1022624, 2038432, 2071200, 55968, 121504, 187040, 252576, 449184, 481952, 514720, 580256, 645792, 711328, 776864, 842400, 907936, 973472, 1006240, 1039008, 1628832, 1759904, 2022048, 64160, 129696, 260768, 326304]

private def bGroup2 : List Nat :=
  [391840, 457376, 522912, 850592, 916128, 1014432, 1047200, 1112736, 1178272, 1309344, 1374880, 1440416, 48032, 113568, 179104, 244640, 441248, 506784, 572320, 637856, 703392, 768928, 1620896, 1686432, 1751968, 1817504, 63920, 129456, 260528, 391600, 522672, 1014192, 1046960, 1112496, 1178032, 1309104, 102176, 233248, 495392, 1150752, 1281824, 1543968, 249632, 511776, 642848, 773920, 1298208, 1560352, 1691424, 1822496, 519968, 913184, 1568544, 2065568, 509088, 1033376, 2081952, 255136, 517280, 1041568, 1303712, 1565856, 2090144, 255648, 517792, 1042080, 636064, 767136, 1029280, 1684640, 1815712, 521376, 783520, 1045664, 1832096, 104096, 235168, 497312, 628384, 759456, 890528, 1021600, 1676960, 1808032, 2070176, 251552, 513696, 775840, 906912, 1037984, 1693344]

private def bGroup3 : List Nat :=
  [1824416, 2086560, 243360, 505504, 636576, 767648, 898720, 1029792, 1291936, 1685152, 1816224, 1947296, 259744, 521888, 784032, 915104, 1046176, 1308320, 1832608, 112544, 243616, 505760, 636832, 767904, 1685408, 1816480, 1047712, 237216, 499360, 1023648, 1285792, 1547936, 2072224, 515744, 777888, 1040032, 1564320, 1048224, 233376, 495520, 626592, 757664, 1150880, 1281952, 1544096, 1675168, 1806240, 249760, 511904, 642976, 774048, 1298336, 1560480, 241568, 372640, 503712, 765856, 896928, 1290144, 1421216, 1552288, 1814432, 1945504, 520096, 782240, 913312, 1568672, 507808, 2065840, 509360, 771504, 1033648, 1557936, 1820080, 2082224, 255408, 517552, 1041840, 1303984, 1566128, 2090416, 1279920, 1542064, 509872, 1296304, 1558448, 1820592, 255920, 518064, 1304496]

private def bGroup4 : List Nat :=
  [1566640, 382384, 447920, 513456, 775600, 1037744, 1430960, 1496496, 1562032, 521648, 914864, 980400, 1045936, 1963440, 366512, 497584, 1152944, 1218480, 1284016, 1415088, 1480624, 1546160, 251824, 382896, 513968, 645040, 776112, 1300400, 1431472, 1497008, 1562544, 1693616, 1047984, 237488, 499632, 1286064, 1548208, 516016, 778160, 1564592, 1031392, 1047776, 499424, 1023712, 2072288, 515808, 1040096, 507616, 1031904, 1048288, 507872, 2067824, 511344, 1035632, 257392, 519536, 1043824, 1305968, 257904, 520048, 2071920, 515440, 1039728, 1564016, 1047920, 499568, 1286000, 1548144, 515952, 778096, 1564528, 2072048, 515568, 1039856, 507376, 1031664, 1048048, 507888, 779380, 779892, 906868, 783988, 915060, 765812, 1814388, 2072056, 515576, 1039864, 1048056, 1047788, 515820]

private theorem classify_m (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj]
    (covered : Covers 3 8 (atlas 3 8))
    (hI5 : Gᶜ.CliqueFree 5) (noTri : ∀ S ⊆ inL, ¬ G.IsNClique 3 S)
    (h0M : ∀ x ∈ inM, ¬ G.Adj 0 x)
    (hdeg : ∀ x ∈ inM, 2 ≤ (inM.filter (G.Adj x)).card ∧ (inM.filter (G.Adj x)).card ≤ 3)
    (hsum : (∑ x ∈ inM, (inM.filter (G.Adj x)).card) = 22) :
    Nonempty (graphOfMask 8 mWord ≃g G.comap mEmb) := by
  classical
  have hc3 : (G.comap mEmb).CliqueFree 3 := by
    intro S hS
    refine noTri (S.map mEmb) ?_ (isNClique_comap mEmb hS)
    intro x hx
    obtain ⟨i, _, rfl⟩ := mem_map.mp hx
    exact m_l i
  have hc4 : (G.comap mEmb)ᶜ.CliqueFree 4 := by
    intro S hS
    apply hI5 (insert 0 (S.map mEmb))
    refine (isNClique_compl_comap mEmb hS).insert ?_
    intro x hx
    obtain ⟨i, _, rfl⟩ := mem_map.mp hx
    exact ⟨by change (0 : Fin 24) ≠ mVertex i; intro h; have := congrArg Fin.val h; simp [mVertex] at this; omega,
      h0M _ (m_mem i)⟩
  obtain ⟨word, hword, ⟨iso⟩⟩ := covered _ ⟨hc3, hc4⟩
  have hemb : ∀ i : Fin 8,
      (univ.filter ((graphOfMask 8 word).Adj i)).card =
        (inM.filter (G.Adj (mEmb (iso i)))).card := by
    intro i
    rw [← m_image]
    refine Finset.card_bij (fun j _ => mEmb (iso j)) ?_ ?_ ?_
    · intro j hj
      exact mem_filter.mpr ⟨mem_map.mpr ⟨iso j, mem_univ _, rfl⟩,
        iso.map_adj_iff.mpr (mem_filter.mp hj).2⟩
    · intro j _ k _ h
      exact iso.injective (mEmb.injective h)
    · intro j hj
      obtain ⟨k, _, rfl⟩ := mem_map.mp (mem_filter.mp hj).1
      refine ⟨iso.symm k, mem_filter.mpr ⟨mem_univ _, ?_⟩, by simp⟩
      exact iso.map_adj_iff.mp (by simpa using (mem_filter.mp hj).2)
  have hsum' : (∑ i : Fin 8, (univ.filter ((graphOfMask 8 word).Adj i)).card) = 22 := by
    rw [← hsum, ← m_image]
    refine Finset.sum_bij (fun i _ => mEmb (iso i))
      (fun i _ => mem_map.mpr ⟨iso i, mem_univ _, rfl⟩)
      (fun i _ j _ hij => iso.injective (mEmb.injective hij)) ?_ ?_
    · intro j hj
      obtain ⟨k, _, rfl⟩ := mem_map.mp hj
      exact ⟨iso.symm k, mem_univ _, by simp⟩
    · intro i _
      rw [m_image]
      exact hemb i
  have hword_eq : word = mWord := by
    have tab : ∀ w ∈ atlas 3 8,
        (∑ i : Fin 8, (univ.filter ((graphOfMask 8 w).Adj i)).card) = 22 → w = mWord := by
      decide +kernel
    exact tab word hword hsum'
  subst word
  exact ⟨iso⟩

private def GroupOne : Prop := ∀ a ∈ ([944204, 1714691] : List Nat), ∀ b ∈ bGroup1, Case a b

def H1 : Prop := Coverage ∧ GroupOne

def H2 : Prop := ∀ a ∈ ([944204, 1714691] : List Nat), ∀ b ∈ bGroup2, Case a b

def H3 : Prop := ∀ a ∈ ([944204, 1714691] : List Nat), ∀ b ∈ bGroup3, Case a b

def H4 : Prop := ∀ a ∈ ([944204, 1714691] : List Nat), ∀ b ∈ bGroup4, Case a b

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1.H3 := by
  classical
  intro h1 h2 h3 h4 a ha G _ hK4 hI5 L M8 R noTri outR h01 h0M hdegL ha7 hcrossL
    hM8deg hsum hdegR hcrossR h01le3 hex_x hA hB hAadj
  obtain ⟨⟨hM8, hB7⟩, h1⟩ := h1
  obtain ⟨mIso⟩ := classify_m G hM8 hI5 noTri h0M hM8deg hsum
  obtain ⟨b, hb, ⟨bIso⟩⟩ := hB7 (G.comap bEmb) (by
    refine ⟨hK4.comap (SimpleGraph.Embedding.comap bEmb G).isContained, ?_⟩
    intro S hS
    refine outR (S.map bEmb) ?_ (isNClique_compl_comap bEmb hS)
    intro x hx
    obtain ⟨i, _, rfl⟩ := mem_map.mp hx
    exact b_r i)
  let σ := permBlocks mIso.toEquiv bIso.toEquiv
  have hL (v : Fin 24) : σ v ∈ L ↔ v ∈ L := (preserves _ _ v).1
  have hM (v : Fin 24) : σ v ∈ M8 ↔ v ∈ M8 := (preserves _ _ v).2.1
  have hR (v : Fin 24) : σ v ∈ R ↔ v ∈ R := (preserves _ _ v).2.2
  have hs0 : σ 0 = 0 := permBlocks_0 _ _
  have hs1 : σ 1 = 1 := permBlocks_1 _ _
  have hsA (i : Fin 7) : σ (aVertex i) = aVertex i := permBlocks_a _ _ _
  have hsB (i : Fin 7) : σ (bVertex i) = bVertex (bIso i) := permBlocks_b _ _ _
  have hsM (i : Fin 8) : σ (mVertex i) = mVertex (mIso i) := permBlocks_m _ _ _
  have hCase : Case a b := by
    change b ∈ bGroup1 ++ bGroup2 ++ bGroup3 ++ bGroup4 at hb
    simp only [List.mem_append] at hb
    rcases hb with ((hb | hb) | hb) | hb
    · exact h1 a ha b hb
    · exact h2 a ha b hb
    · exact h3 a ha b hb
    · exact h4 a ha b hb
  let G' := G.comap σ
  have CL (v : Fin 24) : (L.filter (G'.Adj v)).card = (L.filter (G.Adj (σ v))).card :=
    filter_card_eq_of_equiv σ hL (fun _ _ => Iff.rfl)
  have CM (v : Fin 24) : (M8.filter (G'.Adj v)).card = (M8.filter (G.Adj (σ v))).card :=
    filter_card_eq_of_equiv σ hM (fun _ _ => Iff.rfl)
  have CR (v : Fin 24) : (R.filter (G'.Adj v)).card = (R.filter (G.Adj (σ v))).card :=
    filter_card_eq_of_equiv σ hR (fun _ _ => Iff.rfl)
  refine @hCase G' _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · exact hK4.comap (SimpleGraph.Embedding.comap σ.toEmbedding G).isContained
  · exact hI5.comap
      (SimpleGraph.Embedding.complEquiv (SimpleGraph.Embedding.comap σ.toEmbedding G)).isContained
  · intro S hS hC
    refine noTri (S.map σ.toEmbedding) ?_ (isNClique_comap σ.toEmbedding hC)
    intro x hx
    obtain ⟨v, hv, rfl⟩ := mem_map.mp hx
    exact (hL v).mpr (hS hv)
  · intro S hS hC
    refine outR (S.map σ.toEmbedding) ?_ (isNClique_compl_comap σ.toEmbedding hC)
    intro x hx
    obtain ⟨v, hv, rfl⟩ := mem_map.mp hx
    exact (hR v).mpr (hS hv)
  · change G.Adj (σ 0) (σ 1)
    rw [hs0, hs1]
    exact h01
  · intro x hx
    change ¬ G.Adj (σ 0) (σ x)
    rw [hs0]
    exact h0M (σ x) ((hM x).mpr hx)
  · intro v hv
    rw [CL]
    exact hdegL _ ((hL v).mpr hv)
  · rw [CR, hs0]
    exact ha7
  · intro v hv
    rw [CR, degree_comap σ v]
    exact hcrossL _ ((hL v).mpr hv)
  · intro v hv
    rw [CM]
    exact hM8deg _ ((hM v).mpr hv)
  · rw [Finset.sum_congr rfl (fun x _ => CM x), ← hsum]
    refine Finset.sum_bij (fun i _ => σ i) (fun i hi => (hM i).mpr hi)
      (fun _ _ _ _ hij => σ.injective hij) ?_ (fun _ _ => rfl)
    intro j hj
    exact ⟨σ.symm j, (hM _).mp (by simpa using hj), by simp⟩
  · intro u hu
    rw [CR]
    exact hdegR _ ((hR u).mpr hu)
  · intro u hu
    rw [CL, degree_comap σ u]
    exact hcrossR _ ((hR u).mpr hu)
  · have he : (R.filter (fun u => G'.Adj 0 u ∧ G'.Adj 1 u)).card =
        (R.filter (fun u => G.Adj 0 u ∧ G.Adj 1 u)).card := by
      refine filter_card_eq_of_equiv σ hR (fun x _ => ?_)
      change (G.Adj (σ 0) (σ x) ∧ G.Adj (σ 1) (σ x)) ↔ _
      rw [hs0, hs1]
    rwa [he]
  · obtain ⟨x, hx, hxc⟩ := hex_x
    refine ⟨σ.symm x, (hM _).mp (by simpa using hx), ?_⟩
    have he : (R.filter (fun u => G'.Adj 0 u ∨ G'.Adj (σ.symm x) u)).card =
        (R.filter (fun u => G.Adj 0 u ∨ G.Adj x u)).card := by
      refine filter_card_eq_of_equiv σ hR (fun u _ => ?_)
      change (G.Adj (σ 0) (σ u) ∨ G.Adj (σ (σ.symm x)) (σ u)) ↔ _
      rw [hs0, σ.apply_symm_apply]
    rwa [he]
  · intro i
    change G.Adj (σ 0) (σ (aVertex i))
    rw [hs0, hsA]
    exact hA i
  · intro i
    change ¬ G.Adj (σ 0) (σ (bVertex i))
    rw [hs0, hsB]
    exact hB (bIso i)
  · intro i j hij
    change G.Adj (σ (aVertex i)) (σ (aVertex j)) ↔ _
    rw [hsA, hsA]
    exact hAadj i j hij
  · intro i j hij
    change G.Adj (σ (mVertex i)) (σ (mVertex j)) ↔ _
    rw [hsM, hsM]
    exact mIso.map_adj_iff.trans (adj_graphOfMask_of_lt hij)
  · intro i j hij
    change G.Adj (σ (bVertex i)) (σ (bVertex j)) ↔ _
    rw [hsB, hsB]
    exact bIso.map_adj_iff.trans (adj_graphOfMask_of_lt hij)

end OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1
