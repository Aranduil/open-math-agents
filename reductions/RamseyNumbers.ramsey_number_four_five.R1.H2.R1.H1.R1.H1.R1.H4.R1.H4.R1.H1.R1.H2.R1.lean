import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1
import Mathlib

-- Reduction RamseyNumbers.ramsey_number_four_five.R1.H2.R1.H1.R1.H1.R1.H4.R1.H4.R1.H1.R1.H2.R1
-- of step RamseyNumbers.ramsey_number_four_five.R1.H2.R1.H1.R1.H1.R1.H4.R1.H4.R1.H1.R1.H2

/-!
# Split `a = 7, ∑_{M8} deg_{M8} = 22` by the 9 `(3,4;7)` isomorphism classes of `A = N_R(0)`

Classifies `A = R ∩ N(0)` (`|A| = 7`, `(3,4;7)`) via `atlas_complete_7` into
four balanced groups (`H1`..`H4`), relabeling `Fin 24` inside `R` so `A = {10..16}`
and `B = {17..23}` with `A` pinned to the atlas bitmask `w`.
-/

open Finset SimpleGraph

namespace OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1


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
private def Valid {α : Type*} (G : SimpleGraph α) : Prop := G.CliqueFree 3 ∧ Gᶜ.CliqueFree 4

private theorem valid_of_embedding {α β : Type*} {G : SimpleGraph α} {H : SimpleGraph β}
    (e : G ↪g H) (h : Valid H) : Valid G :=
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

local instance (n word : Nat) : Decidable (Valid (graphOfMask n word)) :=
  @instDecidableAnd ((graphOfMask n word).CliqueFree 3) ((graphOfMask n word)ᶜ.CliqueFree 4)
    (decidableCliqueFree (graphOfMask n word) 3) (decidableCliqueFree (graphOfMask n word)ᶜ 4)

/-- The atlas contains a graph isomorphic to each valid graph of this order. -/
private def Covers (n : Nat) (atlas : List Nat) : Prop :=
  ∀ G : SimpleGraph (Fin n), Valid G → ∃ word ∈ atlas, Nonempty (graphOfMask n word ≃g G)

/-- Every graph on no vertices is represented by the zero word. -/
private theorem covers_zero : Covers 0 [0] := by
  intro G _
  have eq : G = graphOfMask 0 0 := by ext i; exact Fin.elim0 i
  subst G
  exact ⟨0,by simp,⟨SimpleGraph.Iso.refl⟩⟩

/-- A smaller atlas and a finite extension certificate imply atlas completeness
at the next order. The relabeling fixes the last vertex. -/
private theorem covers_succ {n : Nat} {atlas next : List Nat} (covered : Covers n atlas)
    (step : ∀ word ∈ atlas, ∀ mask < 2^n,
      Valid (graphOfMask (n+1) (extendWord n word mask)) →
        ∃ target ∈ next, Nonempty (graphOfMask (n+1) target ≃g
          graphOfMask (n+1) (extendWord n word mask))) : Covers (n+1) next := by
  classical
  intro G hG
  let H : SimpleGraph (Fin n) := G.comap Fin.castSucc
  have hH : Valid H := valid_of_embedding (SimpleGraph.Embedding.comap Fin.castSuccEmb G) hG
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

private def atlas : Nat → List Nat
  | 0 => [0]
  | 1 => [0]
  | 2 => [0, 1]
  | 3 => [0, 2, 6]
  | 4 => [8, 24, 56, 18, 26, 30]
  | 5 => [136, 200, 392, 456, 216, 344, 472, 504, 410]
  | 6 => [4232, 5256, 7304, 6344, 7368, 10440, 14536, 6536, 7560, 7624, 14792, 6488, 7512, 7640, 7672]
  | 7 => [480904, 944196, 944204, 483585, 746529, 1581345, 666115, 1714691, 946323]
  | _ => []

private def offsets : Array Nat := #[0, 1, 3, 11, 35, 131, 419]

private def witnesses : Array Nat := #[
  0x231030000032106000002301500000231050000023102800000000d0000003215800000000d000001320200000321050000032104000001023200000231010000032103000003102200000312020000030211000003210200000320110000032101800000020f80000000070000001203000000102300000012020000002103000000201200000021020000002101000000010200000001010000000001,
  0x432148000000019800000001a800000001980000002170000432107000043201600004321060000340213000043210500003420120000342102800000021780000000190000402134800000001900000432128000000019000004231280000000198000000217000043210400004321030000431202000043120100004321020000432101800000021e8000000217800000000d800000000e800000000d,
  0x43216800000001a800000001a00000321460000243103800000001500000234168000000015000023401300000214360000213403000023104300002431018000000019800000001a8000000019800000001c8000000019800000001a80000000198000000217000043210800003410270000341207000034021400003421070000342014000034210480000002178000000019800000001a8000000019,
  0x2431088000000019800000001a80000000190000243107800000001580000000168000000015000023410700002104380000210437000021034700002431058000000015800000001a800000001500001432078000000019800000001a80000000190000243104800000001500004321098000000015000023410600001023470000201436000020134400002431028000000015800000001a8000000015,
  0x51024338000000029800000003280000000298000000227800000003280000000320005132403000504231280000000328000000032800000022e8000000227800000002900053120438000000029000540213280000000298000000235800000002980000002270005432103000534201200054321020005432101800000023c8000000235800000022e8000000227800000001580000000168000000015,
  0x543215800000002980000000328000000029800000022780000000318000000032800000003100015342038000000031800000003280000000318000000227800000002900054321078000000029000054321480000000290005432106800000002980000002270005432105000543210400010243530004531202800000023c800000023c800000022e8000000227800000002980000000328000000029,
  0x80000000348000000029800000003280000000298000000227800000003280000000328000000034800000003480000000328000000032800000022e800000022780000000290005402139800000002900010543248000000029000105342480000000298000000227000543210900054321080004531204000354021200045321040003542012800000022e8000000227800000002980000000328000000029,
  0x80000000348000000029800000003280000000298000000227800000003180000000328000000031800000003480000000318000000032800000003180000002278000000029000543210b800000002900005432178000000029000054231780000000298000000227000543210a00045321090004531205000453120300045321050004532103800000022e8000000227800000002980000000328000000029,
  0x54321a8000000029800000002a80000000298000000227800000003180000000328000000031000054321980000000318000000032800000003180000002278000000029800000002a800000002900004532198000000029800000002a80000000298000000227000021354a000021354900002134590003540218800000023c800000023c800000023c8000000227800000002980000000328000000029,
  0x80000000348000000029800000002a80000000298000000227800000003180000000348000000031800000003480000000310003542017800000003180000002278000000029800000002a800000002900034502178000000029800000002a80000000298000000227000543210d000543210c0002104359000345021400020134590003542014000210435380000002278000000029800000002a8000000029,
  0x80000000348000000029800000002a80000000298000000227800000003180000000328000000031800000003480000000318000000032800000003180000002278000000029800000002a8000000029000054321b8000000029800000002a80000000298000000227000543210e000453201d000453210d0003540219000201354a0003542015000354210580000002278000000029800000002a8000000029,
  0x800000002c8000000029800000002a80000000298000000227800000003180000000328000000031800000003480000000318000000032800000003180000002278000000029800000002a8000000029800000002c8000000029800000002a80000000298000000227000543210f000354102e000354120e000354021a000354210e000354201a000354210a80000002278000000029800000002a8000000029,
  0x80000000348000000029800000002a8000000029000254310b800000002580000000328000000025800000003480000000328000000032000250134b00025431078000000025800000002a8000000025000205431b8000000029800000002a800000002900020543178000000025000210543b80000000250002345017000231054b0002134507000243105700025431068000000029800000002a8000000029,
  0x8000000263800000004980000000528000000049800000024780000000528000000052800000026a800000026380000000528000000052800000024e80000002478000000049800000027180000000498000000263800000004980000002558000000049800000024780000002788000000271800000026a8000000263800000025c8000000255800000024e80000002478000000025800000002a8000000025,
  0x80000000648000000049800000005280000000498000000247800000005280000000528000000064800000006480000000528000000052800000024e8000000247800000004980000000648000000049800000006480000000498000000255800000004980000002478000000064800000006480000000648000000064800000025c8000000255800000024e8000000247800000004980000000528000000049,
  0x65123044800000004980000000528000000049800000024780000000528000000052800000026a800000026a80000000528000000052800000024e80000002478000000049006502314480000000490063145026800000004980000002558000000049800000024780000002788000000278800000026a800000026a800000025c8000000255800000024e8000000247800000004980000000528000000049,
  0x80000000648000000049800000005280000000498000000247800000006180000000528000000061800000006480000000618000000052800000006180000002478000000049800000006480000000498000000064800000004980000002558000000049800000024780000000618000000064800000006180000000648000000061800000025580000000618000000247800000004980000000528000000049,
  0x652143058000000049800000005280000000498000000247800000005280000000520065203142005640321480000000528000000052800000024e8000000247800000004900650234128000000049005604312480000000498000000255800000004980000002478000000278800000027880000002788000000278800000025c8000000255800000024e8000000247800000004980000000528000000049,
  0x80000000648000000049800000005280000000498000000247800000006180000000528000000061800000006480000000618000000052800000006180000002478000000049800000006280000000498000000064800000004980000000628000000049800000024780000000618000000062800000006180000000648000000061800000006280000000618000000247800000004980000000528000000049,
  0x60542138800000004980000000528000000049800000024780000000518000000052800000005100346052148000000051800000005280000000518000000247800000004900631245088000000049006312450780000000490031250644800000004980000002478000000278800000027880000002788000000278800000025c800000025c800000024e8000000247800000004980000000528000000049,
  0x800000006480000000498000000052800000004980000002478000000051800000005280000000518000000064800000005180000000528000000051800000024780000000498000000062800000004980000000648000000049800000006280000000498000000247800000006280000000628000000064800000006480000000628000000062800000024e8000000247800000004980000000528000000049,
  0x65312041800000004980000000528000000049800000024780000000518000000052800000005100256013428000000051800000005280000000518000000247800000004900531204618000000049000631245880000000490024310652800000004980000002478000000278800000027880000002788000000278800000025c800000025c800000024e8000000247800000004980000000528000000049,
  0x80000000648000000049800000005280000000498000000247800000005180000000528000000051800000006480000000518000000052800000005180000002478000000049800000006280000000498000000064800000004980000000628000000049800000024780000000618000000062800000006180000000648000000061800000006280000000618000000247800000004980000000528000000049,
  0x42560132800000004980000000528000000049800000024780000000518000000052800000005100156403248000000051800000005280000000518000000247800000004900432506128000000049001346052480000000498000000265800000004980000002470042310652001325064400152304640016340526800000025c8000000265800000024e8000000247800000004980000000528000000049,
  0x800000006880000000498000000052800000004980000000688000000051800000005280000000510046520312800000005180000000528000000051800000024780000000498000000062800000004980000000688000000049800000006280000000498000000068800000006280000000620046130252001652034480000000628000000062800000024e8000000247800000004980000000528000000049,
  0x46531201800000004980000000528000000049800000024780000000518000000052800000005100365124058000000051800000005280000000518000000247800000004900432506138000000049003605421880000000490034250612800000004980000002470035120461003612450800360421550006521344800000025c800000025c800000024e8000000247800000004980000000528000000049,
  0x800000006480000000498000000052800000004980000000688000000051800000005280000000518000000064800000005180000000528000000051800000024780000000498000000062800000004980000000648000000049800000006280000000498000000068800000006280000000628000000064800000006480000000628000000062800000024e8000000247800000004980000000528000000049,
  0x80000000548000000049800000005280000000498000000247800000005280000000528000000054800000005480000000528000000052800000024e800000024780000000498000000271800000004980000002718000000049800000027180000000498000000247800000027880000002718000000278800000027180000002788000000271800000024e8000000247800000004980000000528000000049,
  0x80000000548000000049800000005280000000498000000247800000005280000000528000000054800000005480000000528000000052800000024e800000024780000000498000000062800000004980000000648000000049800000006280000000498000000247800000006280000000628000000064800000006480000000628000000062800000024e8000000247800000004980000000528000000049,
  0x80000000548000000049800000005280000000498000000247800000005280000000528000000054800000005480000000528000000052800000024e800000024780000000490065024313800000004900163054288000000049001630452880000000498000000247800000027880000002788000000278800000027880000002788000000278800000024e8000000247800000004980000000528000000049,
  0x80000000548000000049800000005280000000498000000247800000006180000000528000000061800000005480000000618000000052800000006180000002478000000049800000006280000000498000000064800000004980000000628000000049800000024780000000618000000062800000006180000000648000000061800000006280000000618000000247800000004980000000528000000049,
  0x800000005480000000498000000052800000004980000002478000000051800000005280000000518000000054800000005180000000528000000051800000024780000000490024306519800000004900243160538000000049002431065380000000498000000247800000027880000002788000000278800000027880000002788000000278800000024e8000000247800000004980000000528000000049,
  0x80000000548000000049800000005280000000498000000247800000005180000000528000000051800000005480000000518000000052800000005180000002478000000049800000006280000000498000000064800000004980000000628000000049800000024780000000618000000062800000006180000000648000000061800000006280000000618000000247800000004980000000528000000049,
  0x800000005480000000498000000052800000004980000002478000000051800000005280000000518000000054800000005180000000528000000051800000024780000000490065124309800000004900135640218000000049001356042180000000498000000247004230651900065243130015324061000652431200153204610006523412800000024e8000000247800000004980000000528000000049,
  0x800000005480000000498000000052800000004980000000688000000051800000005280000000518000000054800000005180000000528000000051800000024780000000498000000062800000004980000000648000000049800000006280000000498000000068800000006280000000628000000064800000006480000000628000000062800000024e8000000247800000004980000000528000000049,
  0x80000000548000000049800000004a80000000498000000247800000005180000000548000000051800000005480000000510043602515800000005180000002478000000049800000004a800000004900430652158000000049800000004a8000000049800000024780000002788000000278800000027880000002788000000278800000027880000002788000000247800000004980000000528000000049,
  0x80000000548000000049800000004a80000000498000000247800000005180000000628000000051800000005480000000518000000062800000005180000002478000000049800000004a800000004980000000648000000049800000004a80000000498000000247800000006280000000628000000064800000006480000000628000000062004630215580000002478000000049800000004a8000000049,
  0x80000000548000000049800000004a80000000498000000247800000005180000000548000000051800000005480000000510023510641800000005180000002478000000049800000004a800000004900231560418000000049800000004a80000000498000000247800000027880000002788000000278800000027880000002788000000278800000027880000002478000000049800000004a8000000049,
  0x80000000548000000049800000004a80000000498000000247800000005180000000628000000051800000005480000000518000000062800000005180000002478000000049800000004a800000004980000000648000000049800000004a80000000498000000247800000006180000000628000000061800000006480000000618000000062800000006180000002478000000049800000004a8000000049,
  0x80000000548000000049800000004a80000000498000000247800000005180000000528000000051800000005480000000518000000052800000005180000002478000000049800000004a800000004900065124398000000049800000004a80000000498000000247800000027880000002788000000278800000027880000002788000000278800000027880000002478000000049800000004a8000000049,
  0x80000000548000000049800000004a80000000498000000247800000005180000000528000000051800000005480000000518000000052800000005180000002478000000049800000004a800000004980000000648000000049800000004a80000000498000000247800000006180000000628000000061800000006480000000618000000062800000006180000002478000000049800000004a8000000049,
  0x800000004c8000000049800000004a80000000498000000247800000005180000000528000000051800000005480000000518000000052800000005180000002478000000049800000004a8000000049800000004c8000000049800000004a80000000498000000247800000027880000002788000000278800000027880000002788000000278800000027880000002478000000049800000004a8000000049,
  0x800000004c8000000049800000004a80000000498000000247800000005180000000528000000051800000005480000000518000000052800000005180000002478000000049800000004a8000000049800000004c8000000049800000004a80000000498000000247800000006180000000628000000061800000006480000000618000000062800000006180000002478000000049800000004a8000000049,
  0x800000009880000000898000000092800000008980000000988000000092800000009280000002aa80000002aa80000000928000000092800000028e8000000287800000008980000002d1800000008980000002d18000000089800000029580000000898000000287015372640380000002d180000002aa80000002d101742306518000000295800000028e80000002878000000049800000004a8000000049
]

private def witnessCode (stage old mask : Nat) : Nat :=
  let i := offsets[stage]! + old*2^stage + mask
  (witnesses[i/32]! >>> (40*(i%32))) % 2^40


open Finset SimpleGraph

private def chosenLabel (n word : Nat) (v : Fin n) : Fin n :=
  ⟨((word >>> (4*v.val)) % 16) % n, Nat.mod_lt _ v.pos⟩

private def extensionGraph (n old mask : Nat) : SimpleGraph (Fin (n+1)) :=
  graphOfMask (n+1) (extendWord n (atlas n)[old]! mask)

private def targetGraph (n target : Nat) : SimpleGraph (Fin (n+1)) :=
  graphOfMask (n+1) (atlas (n+1))[target]!

private def badSet (n code : Nat) : Finset (Fin n) :=
  univ.filter fun v => code.testBit v.val = true

private def rowCheck (n i mask : Nat) : Prop :=
  let code := witnessCode n i mask
  let dst := (code-1)%16
  let perm := chosenLabel (n+1) ((code-1)/16)
  if code.testBit 39 then
    if code.testBit 9 then (extensionGraph n i mask)ᶜ.IsNClique 4 (badSet (n+1) code)
    else (extensionGraph n i mask).IsNClique 3 (badSet (n+1) code)
  else dst < (atlas (n+1)).length ∧ Function.Injective perm ∧
    ∀ a b, (targetGraph n dst).Adj (perm a) (perm b) ↔ (extensionGraph n i mask).Adj a b

local instance (n i mask : Nat) : Decidable (rowCheck n i mask) := by
  unfold rowCheck extensionGraph targetGraph
  dsimp only
  split
  · split <;> infer_instance
  · infer_instance

private theorem row_sound (n i mask : Nat) (check : rowCheck n i mask)
    (valid : Valid (extensionGraph n i mask)) :
    ∃ target ∈ atlas (n+1), Nonempty (graphOfMask (n+1) target ≃g extensionGraph n i mask) := by
  let code := witnessCode n i mask
  let dst := (code-1)%16
  let perm := chosenLabel (n+1) ((code-1)/16)
  change (if code.testBit 39 then
    if code.testBit 9 then (extensionGraph n i mask)ᶜ.IsNClique 4 (badSet (n+1) code)
    else (extensionGraph n i mask).IsNClique 3 (badSet (n+1) code)
    else dst < (atlas (n+1)).length ∧ Function.Injective perm ∧
      ∀ a b, (targetGraph n dst).Adj (perm a) (perm b) ↔ (extensionGraph n i mask).Adj a b) at check
  split at check
  · split at check
    · exact False.elim (valid.2 _ check)
    · exact False.elim (valid.1 _ check)
  · obtain ⟨dstBound, injective, law⟩ := check
    let iso : extensionGraph n i mask ≃g targetGraph n dst :=
      { toEquiv := Equiv.ofBijective perm (Finite.injective_iff_bijective.mp injective)
        map_rel_iff' := law _ _ }
    refine ⟨(atlas (n+1))[dst]!, ?_, ⟨iso.symm⟩⟩
    rw [getElem!_pos (atlas (n+1)) dst dstBound]
    exact List.getElem_mem dstBound

private theorem check_extension (n : Nat)
    (tabled : ∀ i < (atlas n).length, ∀ mask < 2^n, rowCheck n i mask)
    (old : Nat) (mem : old ∈ atlas n) (mask : Nat) (bound : mask < 2^n)
    (valid : Valid (graphOfMask (n+1) (extendWord n old mask))) :
    ∃ target ∈ atlas (n+1),
      Nonempty (graphOfMask (n+1) target ≃g graphOfMask (n+1) (extendWord n old mask)) := by
  obtain ⟨index, eq⟩ := List.mem_iff_get.mp mem
  have h : (atlas n)[index.val]! = old := by
    rw [getElem!_pos (atlas n) index.val index.isLt]
    exact eq
  have ready : Valid (extensionGraph n index.val mask) := by
    simpa only [extensionGraph, h] using valid
  simpa only [extensionGraph, h] using
    row_sound n index.val mask (tabled _ index.isLt _ bound) ready



private def gate (n i : Nat) : Bool :=
  (List.range (2^n)).all (fun mask => decide (rowCheck n i mask))

private theorem checked_row {n i : Nat} (check : gate n i = true)
    {mask : Nat} (bound : mask < 2^n) : rowCheck n i mask :=
  of_decide_eq_true (List.all_eq_true.mp check mask (List.mem_range.mpr bound))

private def stage0row0 : PLift (gate 0 0 = true) := ⟨by decide +kernel⟩

private def stage1row0 : PLift (gate 1 0 = true) := ⟨by decide +kernel⟩

private def stage2row0 : PLift (gate 2 0 = true) := ⟨by decide +kernel⟩

private def stage2row1 : PLift (gate 2 1 = true) := ⟨by decide +kernel⟩

private def stage3row0 : PLift (gate 3 0 = true) := ⟨by decide +kernel⟩

private def stage3row1 : PLift (gate 3 1 = true) := ⟨by decide +kernel⟩

private def stage3row2 : PLift (gate 3 2 = true) := ⟨by decide +kernel⟩

private def stage4row0 : PLift (gate 4 0 = true) := ⟨by decide +kernel⟩

private def stage4row1 : PLift (gate 4 1 = true) := ⟨by decide +kernel⟩

private def stage4row2 : PLift (gate 4 2 = true) := ⟨by decide +kernel⟩

private def stage4row3 : PLift (gate 4 3 = true) := ⟨by decide +kernel⟩

private def stage4row4 : PLift (gate 4 4 = true) := ⟨by decide +kernel⟩

private def stage4row5 : PLift (gate 4 5 = true) := ⟨by decide +kernel⟩

private def stage5row0 : PLift (gate 5 0 = true) := ⟨by decide +kernel⟩

private def stage5row1 : PLift (gate 5 1 = true) := ⟨by decide +kernel⟩

private def stage5row2 : PLift (gate 5 2 = true) := ⟨by decide +kernel⟩

private def stage5row3 : PLift (gate 5 3 = true) := ⟨by decide +kernel⟩

private def stage5row4 : PLift (gate 5 4 = true) := ⟨by decide +kernel⟩

private def stage5row5 : PLift (gate 5 5 = true) := ⟨by decide +kernel⟩

private def stage5row6 : PLift (gate 5 6 = true) := ⟨by decide +kernel⟩

private def stage5row7 : PLift (gate 5 7 = true) := ⟨by decide +kernel⟩

private def stage5row8 : PLift (gate 5 8 = true) := ⟨by decide +kernel⟩

private def stage6row0 : PLift (gate 6 0 = true) := ⟨by decide +kernel⟩

private def stage6row1 : PLift (gate 6 1 = true) := ⟨by decide +kernel⟩

private def stage6row2 : PLift (gate 6 2 = true) := ⟨by decide +kernel⟩

private def stage6row3 : PLift (gate 6 3 = true) := ⟨by decide +kernel⟩

private def stage6row4 : PLift (gate 6 4 = true) := ⟨by decide +kernel⟩

private def stage6row5 : PLift (gate 6 5 = true) := ⟨by decide +kernel⟩

private def stage6row6 : PLift (gate 6 6 = true) := ⟨by decide +kernel⟩

private def stage6row7 : PLift (gate 6 7 = true) := ⟨by decide +kernel⟩

private def stage6row8 : PLift (gate 6 8 = true) := ⟨by decide +kernel⟩

private def stage6row9 : PLift (gate 6 9 = true) := ⟨by decide +kernel⟩

private def stage6row10 : PLift (gate 6 10 = true) := ⟨by decide +kernel⟩

private def stage6row11 : PLift (gate 6 11 = true) := ⟨by decide +kernel⟩

private def stage6row12 : PLift (gate 6 12 = true) := ⟨by decide +kernel⟩

private def stage6row13 : PLift (gate 6 13 = true) := ⟨by decide +kernel⟩

private def stage6row14 : PLift (gate 6 14 = true) := ⟨by decide +kernel⟩


private theorem allRows7 (n : Nat) (hn : n < 7)
    (i : Nat) (hi : i < (atlas n).length) (mask : Nat) (hm : mask < 2^n) :
    rowCheck n i mask := by
  interval_cases n
  · simp only [atlas, List.length_cons, List.length_nil] at hi
    interval_cases i
    · exact checked_row stage0row0.down hm
  · simp only [atlas, List.length_cons, List.length_nil] at hi
    interval_cases i
    · exact checked_row stage1row0.down hm
  · simp only [atlas, List.length_cons, List.length_nil] at hi
    interval_cases i
    · exact checked_row stage2row0.down hm
    · exact checked_row stage2row1.down hm
  · simp only [atlas, List.length_cons, List.length_nil] at hi
    interval_cases i
    · exact checked_row stage3row0.down hm
    · exact checked_row stage3row1.down hm
    · exact checked_row stage3row2.down hm
  · simp only [atlas, List.length_cons, List.length_nil] at hi
    interval_cases i
    · exact checked_row stage4row0.down hm
    · exact checked_row stage4row1.down hm
    · exact checked_row stage4row2.down hm
    · exact checked_row stage4row3.down hm
    · exact checked_row stage4row4.down hm
    · exact checked_row stage4row5.down hm
  · simp only [atlas, List.length_cons, List.length_nil] at hi
    interval_cases i
    · exact checked_row stage5row0.down hm
    · exact checked_row stage5row1.down hm
    · exact checked_row stage5row2.down hm
    · exact checked_row stage5row3.down hm
    · exact checked_row stage5row4.down hm
    · exact checked_row stage5row5.down hm
    · exact checked_row stage5row6.down hm
    · exact checked_row stage5row7.down hm
    · exact checked_row stage5row8.down hm
  · simp only [atlas, List.length_cons, List.length_nil] at hi
    interval_cases i
    · exact checked_row stage6row0.down hm
    · exact checked_row stage6row1.down hm
    · exact checked_row stage6row2.down hm
    · exact checked_row stage6row3.down hm
    · exact checked_row stage6row4.down hm
    · exact checked_row stage6row5.down hm
    · exact checked_row stage6row6.down hm
    · exact checked_row stage6row7.down hm
    · exact checked_row stage6row8.down hm
    · exact checked_row stage6row9.down hm
    · exact checked_row stage6row10.down hm
    · exact checked_row stage6row11.down hm
    · exact checked_row stage6row12.down hm
    · exact checked_row stage6row13.down hm
    · exact checked_row stage6row14.down hm

private theorem atlas_complete_7 (n : Nat) (bound : n ≤ 7) : Covers n (atlas n) := by
  induction n with
  | zero => exact covers_zero
  | succ n ih =>
    exact covers_succ (ih (by omega)) (check_extension n (allRows7 n (by omega)))

/-- Group 1 (`A7#{0,4,2}`, ~180.0 projected LRAT bins). -/
def H1 : Prop :=
  ∀ w ∈ ([1581345,666115,944196] : List Nat), ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj],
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
  (∀ i j : Fin 7, i < j → (G.Adj ⟨10 + i.val, by omega⟩ ⟨10 + j.val, by omega⟩ ↔ w.testBit (j.val*(j.val-1)/2+i.val) = true)) →
  False

/-- Group 2 (`A7#{8,6}`, ~179.4 projected LRAT bins). -/
def H2 : Prop :=
  ∀ w ∈ ([946323,480904] : List Nat), ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj],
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
  (∀ i j : Fin 7, i < j → (G.Adj ⟨10 + i.val, by omega⟩ ⟨10 + j.val, by omega⟩ ↔ w.testBit (j.val*(j.val-1)/2+i.val) = true)) →
  False

/-- Group 3 (`A7#{7,5}`, ~183.6 projected LRAT bins). -/
def H3 : Prop :=
  ∀ w ∈ ([944204,1714691] : List Nat), ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj],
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
  (∀ i j : Fin 7, i < j → (G.Adj ⟨10 + i.val, by omega⟩ ⟨10 + j.val, by omega⟩ ↔ w.testBit (j.val*(j.val-1)/2+i.val) = true)) →
  False

/-- Group 4 (`A7#{3,1}`, ~185.5 projected LRAT bins). -/
def H4 : Prop :=
  ∀ w ∈ ([746529,483585] : List Nat), ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj],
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
  (∀ i j : Fin 7, i < j → (G.Adj ⟨10 + i.val, by omega⟩ ⟨10 + j.val, by omega⟩ ↔ w.testBit (j.val*(j.val-1)/2+i.val) = true)) →
  False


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

theorem main : H1 → H2 → H3 → H4 → OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1.H2 := by
  classical
  intro h1 h2 h3 h4 G _ hK4 hI5 L M8 R noTri outR h01 h0M hdegL ha hcrossL hM8deg hsum hdegR hcrossR h01le3 hex_x
  let A : Finset (Fin 24) := R.filter (G.Adj 0)
  let B : Finset (Fin 24) := R \ A
  have hRc : R.card = 14 := by decide
  have hAsub : A ⊆ R := Finset.filter_subset _ _
  have hBcard : B.card = 7 := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hAsub, hRc, ha]
  let eA : Fin 7 ≃ A := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, ha])).symm
  let eB : Fin 7 ≃ B := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hBcard])).symm
  let embA : Fin 7 ↪ Fin 24 := ⟨fun i => (eA i).1, fun a b h => eA.injective (Subtype.ext h)⟩
  let GA : SimpleGraph (Fin 7) := G.comap embA
  have hGA3 : GA.CliqueFree 3 := by
    intro S hS
    have hK : G.IsNClique 4 (insert 0 (S.map embA)) := by
      refine (isNClique_comap embA hS).insert fun x hx => ?_
      obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hx
      exact (Finset.mem_filter.mp (eA i).2).2
    exact hK4 _ hK
  have hGA4 : GAᶜ.CliqueFree 4 := by
    intro S hS
    refine outR (S.map embA) ?_ (isNClique_compl_comap embA hS)
    intro x hx
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hx
    exact hAsub (eA i).2
  obtain ⟨w, hw_mem, ⟨iso⟩⟩ := atlas_complete_7 7 (by decide) GA ⟨hGA3, hGA4⟩
  let f : Fin 24 → Fin 24 := fun v =>
    if hv10 : v.val < 10 then v
    else if hv17 : v.val < 17 then (eA (iso ⟨v.val - 10, by omega⟩)).1
    else (eB ⟨v.val - 17, by omega⟩).1
  have hf_R : ∀ v : Fin 24, ¬ v.val < 10 → f v ∈ R := by
    intro v hv
    dsimp only [f]
    rw [dif_neg hv]
    split_ifs
    · exact hAsub (eA _).2
    · exact (Finset.mem_sdiff.mp (eB _).2).1
  have hf_inj : Function.Injective f := by
    intro x y hxy
    by_cases hx10 : x.val < 10 <;> by_cases hy10 : y.val < 10
    · simpa [f, hx10, hy10] using hxy
    · have hyR := hf_R y hy10
      rw [← hxy] at hyR
      have : f x = x := dif_pos hx10
      rw [this] at hyR
      have : (10 : ℕ) ≤ x.val := (Finset.mem_filter.mp hyR).2
      omega
    · have hxR := hf_R x hx10
      rw [hxy] at hxR
      have : f y = y := dif_pos hy10
      rw [this] at hxR
      have : (10 : ℕ) ≤ y.val := (Finset.mem_filter.mp hxR).2
      omega
    · dsimp only [f] at hxy
      rw [dif_neg hx10, dif_neg hy10] at hxy
      by_cases hx17 : x.val < 17 <;> by_cases hy17 : y.val < 17
      · rw [dif_pos hx17, dif_pos hy17] at hxy
        have hi := iso.injective (eA.injective (Subtype.ext hxy))
        have hval := congrArg Fin.val hi
        dsimp only at hval
        ext; omega
      · rw [dif_pos hx17, dif_neg hy17] at hxy
        have hmemA := (eA (iso ⟨x.val - 10, by omega⟩)).2
        have hmemB := (eB ⟨y.val - 17, by omega⟩).2
        rw [hxy] at hmemA
        exact absurd hmemA (Finset.mem_sdiff.mp hmemB).2
      · rw [dif_neg hx17, dif_pos hy17] at hxy
        have hmemA := (eA (iso ⟨y.val - 10, by omega⟩)).2
        have hmemB := (eB ⟨x.val - 17, by omega⟩).2
        rw [← hxy] at hmemA
        exact absurd hmemA (Finset.mem_sdiff.mp hmemB).2
      · rw [dif_neg hx17, dif_neg hy17] at hxy
        have hi := eB.injective (Subtype.ext hxy)
        have hval := congrArg Fin.val hi
        dsimp only at hval
        ext; omega
  let σ : Fin 24 ≃ Fin 24 := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj)
  have hσ_L : ∀ v : Fin 24, v.val < 10 → σ v = v := fun v hv => dif_pos hv
  have hσ_in_L : ∀ v : Fin 24, σ v ∈ L ↔ v ∈ L := by
    intro v
    by_cases hv : v.val < 10
    · simp [hσ_L v hv, L, hv]
    · have hR := hf_R v hv
      have h10 : 10 ≤ (σ v).val := (Finset.mem_filter.mp hR).2
      simp [L, hv, show ¬ (σ v).val < 10 by omega]
  have hσ_in_M8 : ∀ v : Fin 24, σ v ∈ M8 ↔ v ∈ M8 := by
    intro v
    by_cases hv : v.val < 10
    · simp [hσ_L v hv, M8]
    · have hR := hf_R v hv
      have h10 : 10 ≤ (σ v).val := (Finset.mem_filter.mp hR).2
      simp [M8, hv, show ¬ (σ v).val < 10 by omega]
  have hσ_in_R : ∀ v : Fin 24, σ v ∈ R ↔ v ∈ R := by
    intro v
    have := hσ_in_L v
    simp only [L, R, Finset.mem_filter, Finset.mem_univ, true_and] at this ⊢
    omega
  let G' : SimpleGraph (Fin 24) := G.comap σ
  have hG'K4 : G'.CliqueFree 4 := hK4.comap (SimpleGraph.Embedding.comap σ.toEmbedding G).isContained
  have hG'I5 : G'ᶜ.CliqueFree 5 :=
    hI5.comap (SimpleGraph.Embedding.complEquiv (SimpleGraph.Embedding.comap σ.toEmbedding G)).isContained
  have hG'noTri : ∀ S ⊆ L, ¬ G'.IsNClique 3 S := by
    intro S hSL hS
    refine noTri (S.map σ.toEmbedding) ?_ (isNClique_comap σ.toEmbedding hS)
    intro x hx
    obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp hx
    exact (hσ_in_L v).mpr (hSL hv)
  have hG'outR : ∀ S ⊆ R, ¬ G'ᶜ.IsNClique 4 S := by
    intro S hSR hS
    refine outR (S.map σ.toEmbedding) ?_ (isNClique_compl_comap σ.toEmbedding hS)
    intro x hx
    obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp hx
    exact (hσ_in_R v).mpr (hSR hv)
  have hσ0 : σ 0 = 0 := hσ_L 0 (by decide)
  have hσ1 : σ 1 = 1 := hσ_L 1 (by decide)
  have hG'01 : G'.Adj 0 1 := by simpa [G', hσ0, hσ1] using h01
  have hG'0M : ∀ x ∈ M8, ¬ G'.Adj 0 x := by
    intro x hx
    have hx10 : x.val < 10 := (Finset.mem_filter.mp hx).2.2
    simpa [G', hσ0, hσ_L x hx10] using h0M x hx
  have hG'degL : ∀ v ∈ L, 1 ≤ (L.filter (G'.Adj v)).card ∧ (L.filter (G'.Adj v)).card ≤ 4 := by
    intro v hv
    have hv10 : v.val < 10 := (Finset.mem_filter.mp hv).2
    have hcard : (L.filter (G'.Adj v)).card = (L.filter (G.Adj v)).card := by
      refine filter_card_eq_of_equiv σ hσ_in_L fun x _ => ?_
      change G.Adj (σ v) (σ x) ↔ G.Adj v (σ x)
      rw [hσ_L v hv10]
    rw [hcard]; exact hdegL v hv
  have hG'a : (R.filter (G'.Adj 0)).card = 7 := by
    have hcard : (R.filter (G'.Adj 0)).card = (R.filter (G.Adj 0)).card := by
      refine filter_card_eq_of_equiv σ hσ_in_R fun x _ => ?_
      change G.Adj (σ 0) (σ x) ↔ G.Adj 0 (σ x)
      rw [hσ0]
    rw [hcard]; exact ha
  have hG'crossL : ∀ v ∈ L, (R.filter (G'.Adj v)).card ≤ 8 ∧ 7 ≤ G'.degree v := by
    intro v hv
    have hv10 : v.val < 10 := (Finset.mem_filter.mp hv).2
    have hcard : (R.filter (G'.Adj v)).card = (R.filter (G.Adj v)).card := by
      refine filter_card_eq_of_equiv σ hσ_in_R fun x _ => ?_
      change G.Adj (σ v) (σ x) ↔ G.Adj v (σ x)
      rw [hσ_L v hv10]
    rw [hcard, degree_comap σ v, hσ_L v hv10]
    exact hcrossL v hv
  have hG'M8deg : ∀ x ∈ M8, 2 ≤ (M8.filter (G'.Adj x)).card ∧ (M8.filter (G'.Adj x)).card ≤ 3 := by
    intro x hx
    have hx10 : x.val < 10 := (Finset.mem_filter.mp hx).2.2
    have hcard : (M8.filter (G'.Adj x)).card = (M8.filter (G.Adj x)).card := by
      refine filter_card_eq_of_equiv σ hσ_in_M8 fun y _ => ?_
      change G.Adj (σ x) (σ y) ↔ G.Adj x (σ y)
      rw [hσ_L x hx10]
    rw [hcard]; exact hM8deg x hx
  have hG'sum : (∑ x ∈ M8, (M8.filter (G'.Adj x)).card) = 22 := by
    have hcong : ∀ x ∈ M8, (M8.filter (G'.Adj x)).card = (M8.filter (G.Adj x)).card := by
      intro x hx
      have hx10 : x.val < 10 := (Finset.mem_filter.mp hx).2.2
      refine filter_card_eq_of_equiv σ hσ_in_M8 fun y _ => ?_
      change G.Adj (σ x) (σ y) ↔ G.Adj x (σ y)
      rw [hσ_L x hx10]
    rw [Finset.sum_congr rfl hcong]; exact hsum
  have hG'degR : ∀ u ∈ R, 5 ≤ (R.filter (G'.Adj u)).card ∧ (R.filter (G'.Adj u)).card ≤ 8 := by
    intro u hu
    have hcard : (R.filter (G'.Adj u)).card = (R.filter (G.Adj (σ u))).card :=
      filter_card_eq_of_equiv σ hσ_in_R (fun _ _ => Iff.rfl)
    rw [hcard]; exact hdegR (σ u) ((hσ_in_R u).mpr hu)
  have hG'crossR : ∀ u ∈ R, 2 ≤ (L.filter (G'.Adj u)).card ∧ (L.filter (G'.Adj u)).card ≤ 8 ∧
      7 ≤ G'.degree u ∧ G'.degree u ≤ 13 := by
    intro u hu
    have hcard : (L.filter (G'.Adj u)).card = (L.filter (G.Adj (σ u))).card :=
      filter_card_eq_of_equiv σ hσ_in_L (fun _ _ => Iff.rfl)
    rw [hcard, degree_comap σ u]
    exact hcrossR (σ u) ((hσ_in_R u).mpr hu)
  have hG'01le3 : (R.filter (fun u => G'.Adj 0 u ∧ G'.Adj 1 u)).card ≤ 3 := by
    have hcard : (R.filter (fun u => G'.Adj 0 u ∧ G'.Adj 1 u)).card =
        (R.filter (fun u => G.Adj 0 u ∧ G.Adj 1 u)).card := by
      refine filter_card_eq_of_equiv σ hσ_in_R fun u _ => ?_
      change G.Adj (σ 0) (σ u) ∧ G.Adj (σ 1) (σ u) ↔ G.Adj 0 (σ u) ∧ G.Adj 1 (σ u)
      rw [hσ0, hσ1]
    rw [hcard]; exact h01le3
  have hG'ex : ∃ x ∈ M8, 8 ≤ (R.filter (fun u => G'.Adj 0 u ∨ G'.Adj x u)).card := by
    obtain ⟨x, hxM, hxc⟩ := hex_x
    have hx10 : x.val < 10 := (Finset.mem_filter.mp hxM).2.2
    refine ⟨x, hxM, ?_⟩
    have hcard : (R.filter (fun u => G'.Adj 0 u ∨ G'.Adj x u)).card =
        (R.filter (fun u => G.Adj 0 u ∨ G.Adj x u)).card := by
      refine filter_card_eq_of_equiv σ hσ_in_R fun u _ => ?_
      change G.Adj (σ 0) (σ u) ∨ G.Adj (σ x) (σ u) ↔ G.Adj 0 (σ u) ∨ G.Adj x (σ u)
      rw [hσ0, hσ_L x hx10]
    rw [hcard]; exact hxc
  have hG'A : ∀ i : Fin 7, G'.Adj 0 ⟨10 + i.val, by omega⟩ := by
    intro i
    have hi10 : ¬ (⟨10 + i.val, by omega⟩ : Fin 24).val < 10 := by dsimp; omega
    have hi17 : (⟨10 + i.val, by omega⟩ : Fin 24).val < 17 := by dsimp; omega
    have hσi : σ ⟨10 + i.val, by omega⟩ = (eA (iso i)).1 := by
      change f ⟨10 + i.val, by omega⟩ = _
      dsimp only [f]
      rw [dif_neg hi10, dif_pos hi17]
      congr 2; ext; simp
    change G.Adj (σ 0) (σ ⟨10 + i.val, by omega⟩)
    rw [hσ0, hσi]
    exact (Finset.mem_filter.mp (eA (iso i)).2).2
  have hG'B : ∀ j : Fin 7, ¬ G'.Adj 0 ⟨17 + j.val, by omega⟩ := by
    intro j
    have hj10 : ¬ (⟨17 + j.val, by omega⟩ : Fin 24).val < 10 := by dsimp; omega
    have hj17 : ¬ (⟨17 + j.val, by omega⟩ : Fin 24).val < 17 := by dsimp; omega
    have hσj : σ ⟨17 + j.val, by omega⟩ = (eB j).1 := by
      change f ⟨17 + j.val, by omega⟩ = _
      dsimp only [f]
      rw [dif_neg hj10, dif_neg hj17]
      congr 2; ext; simp
    change ¬ G.Adj (σ 0) (σ ⟨17 + j.val, by omega⟩)
    rw [hσ0, hσj]
    intro hadj
    exact (Finset.mem_sdiff.mp (eB j).2).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp (eB j).2).1, hadj⟩)
  have hG'Aadj : ∀ i j : Fin 7, i < j →
      (G'.Adj ⟨10 + i.val, by omega⟩ ⟨10 + j.val, by omega⟩ ↔ w.testBit (j.val * (j.val - 1) / 2 + i.val) = true) := by
    intro i j hij
    have hi10 : ¬ (⟨10 + i.val, by omega⟩ : Fin 24).val < 10 := by dsimp; omega
    have hi17 : (⟨10 + i.val, by omega⟩ : Fin 24).val < 17 := by dsimp; omega
    have hj10 : ¬ (⟨10 + j.val, by omega⟩ : Fin 24).val < 10 := by dsimp; omega
    have hj17 : (⟨10 + j.val, by omega⟩ : Fin 24).val < 17 := by dsimp; omega
    have hσi : σ ⟨10 + i.val, by omega⟩ = (eA (iso i)).1 := by
      change f ⟨10 + i.val, by omega⟩ = _
      dsimp only [f]; rw [dif_neg hi10, dif_pos hi17]; congr 2; ext; simp
    have hσj : σ ⟨10 + j.val, by omega⟩ = (eA (iso j)).1 := by
      change f ⟨10 + j.val, by omega⟩ = _
      dsimp only [f]; rw [dif_neg hj10, dif_pos hj17]; congr 2; ext; simp
    change G.Adj (σ ⟨10 + i.val, by omega⟩) (σ ⟨10 + j.val, by omega⟩) ↔ _
    rw [hσi, hσj]
    change GA.Adj (iso i) (iso j) ↔ _
    rw [iso.map_adj_iff]
    exact adj_graphOfMask_of_lt hij
  simp only [atlas, List.mem_cons, List.not_mem_nil, or_false] at hw_mem
  rcases hw_mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact @h2 480904 (by decide) G' _ hG'K4 hG'I5 hG'noTri hG'outR hG'01 hG'0M hG'degL hG'a hG'crossL hG'M8deg hG'sum hG'degR hG'crossR hG'01le3 hG'ex hG'A hG'B hG'Aadj
  · exact @h1 944196 (by decide) G' _ hG'K4 hG'I5 hG'noTri hG'outR hG'01 hG'0M hG'degL hG'a hG'crossL hG'M8deg hG'sum hG'degR hG'crossR hG'01le3 hG'ex hG'A hG'B hG'Aadj
  · exact @h3 944204 (by decide) G' _ hG'K4 hG'I5 hG'noTri hG'outR hG'01 hG'0M hG'degL hG'a hG'crossL hG'M8deg hG'sum hG'degR hG'crossR hG'01le3 hG'ex hG'A hG'B hG'Aadj
  · exact @h4 483585 (by decide) G' _ hG'K4 hG'I5 hG'noTri hG'outR hG'01 hG'0M hG'degL hG'a hG'crossL hG'M8deg hG'sum hG'degR hG'crossR hG'01le3 hG'ex hG'A hG'B hG'Aadj
  · exact @h4 746529 (by decide) G' _ hG'K4 hG'I5 hG'noTri hG'outR hG'01 hG'0M hG'degL hG'a hG'crossL hG'M8deg hG'sum hG'degR hG'crossR hG'01le3 hG'ex hG'A hG'B hG'Aadj
  · exact @h1 1581345 (by decide) G' _ hG'K4 hG'I5 hG'noTri hG'outR hG'01 hG'0M hG'degL hG'a hG'crossL hG'M8deg hG'sum hG'degR hG'crossR hG'01le3 hG'ex hG'A hG'B hG'Aadj
  · exact @h1 666115 (by decide) G' _ hG'K4 hG'I5 hG'noTri hG'outR hG'01 hG'0M hG'degL hG'a hG'crossL hG'M8deg hG'sum hG'degR hG'crossR hG'01le3 hG'ex hG'A hG'B hG'Aadj
  · exact @h3 1714691 (by decide) G' _ hG'K4 hG'I5 hG'noTri hG'outR hG'01 hG'0M hG'degL hG'a hG'crossL hG'M8deg hG'sum hG'degR hG'crossR hG'01le3 hG'ex hG'A hG'B hG'Aadj
  · exact @h2 946323 (by decide) G' _ hG'K4 hG'I5 hG'noTri hG'outR hG'01 hG'0M hG'degL hG'a hG'crossL hG'M8deg hG'sum hG'degR hG'crossR hG'01le3 hG'ex hG'A hG'B hG'Aadj

end OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1
