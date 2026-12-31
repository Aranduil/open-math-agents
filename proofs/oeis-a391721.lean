import OMAStatements.S_oeis_a391721

/-!
The 33-edge witness is built from two independently searched spanning-path gadgets sharing
their endpoints 0 and 1. Separate certificates verify the spanning paths before gluing.
The two-port decomposition was motivated by an earlier witness shared by @Elenion88.
-/

open OMA.S_oeis_a391721

namespace CycleCertificate
open Function renaming Injective → injF
open List renaming finRange → rangeF, mem_finRange → inF
open Fin renaming ext → extF


abbrev V := Fin 18
abbrev Edge := V × V

def conflict (e f : Edge) : Bool :=
  (e.1 == f.1 && e.2 != f.2) ||
  (e.1 == f.2 && e.2 != f.1) ||
  (e.2 == f.1 && e.1 != f.2) ||
  (e.2 == f.2 && e.1 != f.1)

lemma conflict_imp (R : SimpleGraph V)
    {e f : Edge} (h : conflict e f) (he : R.Adj e.1 e.2) (hf : R.Adj f.1 f.2) :
    HasP3 R := by
  rcases e with ⟨a, b⟩
  rcases f with ⟨c, d⟩
  simp only [conflict, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at h
  rcases h with ((⟨rfl, h⟩ | ⟨rfl, h⟩) | ⟨rfl, h⟩) | ⟨rfl, h⟩
  · exact ⟨_, _, _, h, he, hf⟩
  · exact ⟨_, _, _, h, he, hf.symm⟩
  · exact ⟨_, _, _, h, he.symm, hf⟩
  · exact ⟨_, _, _, h, he.symm, hf.symm⟩

def blueOK (red blue : List Edge) (e : Edge) : Bool :=
  blue.contains e || blue.contains e.swap || red.any (conflict e)

lemma isBlue_sound (R : SimpleGraph V)
    {red blue : List Edge} {e : Edge} (hr : ¬ HasP3 R)
    (hred : ∀ f ∈ red, R.Adj f.1 f.2)
    (hblue : ∀ f ∈ blue, ¬ R.Adj f.1 f.2) (h : blueOK red blue e) :
    ¬ R.Adj e.1 e.2 := by
  simp only [blueOK, Bool.or_eq_true, List.contains_iff_mem, List.any_eq_true] at h
  rcases h with (h | h) | ⟨f, hf, hc⟩
  · exact hblue _ h
  · exact λ he ↦ hblue _ h (he.symm)
  · exact λ he ↦ hr (conflict_imp R hc he (hred _ hf))

lemma cycle_sound {n : ℕ} {G : SimpleGraph V}
    (c : Fin (n + 1) → Fin 18) (hinj : injF c)
    (he : ∀ i, G.Adj (c i) (c (i + 1))) : HasCycle (n + 1) G := by
  let f (i : ℕ) : Fin (n + 1) := ⟨i % (n + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩
  refine ⟨c ∘ f, ?_, ?_⟩
  · intro i hi j hj hij
    have hf : f i = f j := hinj hij
    change i < n + 1 at hi
    change j < n + 1 at hj
    simpa [f, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] using congrArg Fin.val hf
  · intro i hi
    have hsucc : f ((i + 1) % (n + 1)) = f i + 1 := by
      apply extF
      simp [f, Fin.add_def, Nat.mod_eq_of_lt hi, Nat.add_mod]
    simpa [Function.comp_def, hsucc] using he (f i)

def posV {k : ℕ} (c : List V) (i : Fin (k + 1)) : V :=
  (getElem? c i.val).getD 0

lemma vertexAt_inj {k : ℕ} (c : List V) (hlen : c.length = k + 1)
    (hd : c.Nodup) : injF (posV (k := k) c) := by
  intro i j h
  have hi : i.val < c.length := hlen.symm ▸ i.isLt
  have hj : j.val < c.length := hlen.symm ▸ j.isLt
  simp only [posV, getElem?_pos c i.val hi, getElem?_pos c j.val hj, Option.getD_some] at h
  exact extF (hd.getElem_inj_iff.mp h)

def inside (side : Bool) (v : V) : Prop :=
  if side then v.val < 2 ∨ 12 ≤ v.val else v.val < 12

private instance (side : Bool) (v : V) : Decidable (inside side v) := by
  unfold inside
  infer_instance

/-- Cyclic ordering with its initial edge (0,1) omitted. -/
private structure Pth (k : ℕ) (side : Bool) (G : SimpleGraph V) where
  idx : Fin (k + 1) → V
  inj : injF idx
  zero : idx 0 = 0
  one : idx 1 = 1
  support : ∀ i, inside side (idx i)
  adj : ∀ i, i ≠ 0 → G.Adj (idx i) (idx (i + 1))

private inductive Cert (k : ℕ) (side : Bool) (G : SimpleGraph V) where
  | cut (u v : V) (blue red : Cert k side G)
  | done (path : Pth k side G)

def check {k : ℕ} {side : Bool} {G : SimpleGraph V}
    (red blue : List Edge) : Cert k side G → Bool
  | .cut u v b r => check red ((u,v) :: blue) b && check ((u,v) :: red) blue r
  | .done path => (rangeF (k + 1)).all λ i ↦
      i == 0 || blueOK red blue (path.idx i, path.idx (i + 1))

lemma check_sound {k : ℕ} {side : Bool} {G R : SimpleGraph V}
    (hr : ¬ HasP3 R) (cert : Cert k side G) {red blue : List Edge}
    (hred : ∀ e ∈ red, R.Adj e.1 e.2) (hblue : ∀ e ∈ blue, ¬ R.Adj e.1 e.2)
    (h : check red blue cert) : Nonempty (Pth k side (G \ R)) := by
  induction cert generalizing red blue with
  | cut u v b r ihb ihr =>
    rw [check, Bool.and_eq_true] at h
    by_cases he : R.Adj u v
    · exact ihr (by simpa using And.intro he hred) hblue h.2
    · exact ihb hred (by simpa using And.intro he hblue) h.1
  | done path =>
    rw [check, List.all_eq_true] at h
    refine ⟨⟨path.idx, path.inj, path.zero, path.one, path.support, ?_⟩⟩
    intro i hi
    have hb := h i (inF i)
    exact ⟨path.adj i hi, isBlue_sound R hr hred hblue (by simpa [hi] using hb)⟩

def hostEdges : Finset (Sym2 V) :=
  {s(8, 9), s(2, 3), s(6, 9), s(2, 7), s(5, 6), s(6, 7), s(7, 8), s(5, 8), s(7, 10), s(5, 11), s(0, 11), s(9, 11), s(0, 8), s(3, 10), s(4, 10), s(2, 4), s(1, 3), s(1, 4), s(3, 6), s(4, 11), s(1, 12), s(13, 17), s(0, 14), s(14, 15), s(15, 16), s(16, 17), s(14, 17), s(1, 17), s(12, 16), s(13, 15), s(12, 13), s(0, 13), s(12, 14)}
def host : SimpleGraph V := SimpleGraph.fromEdgeSet ↑hostEdges

private instance hostDecidable : DecidableRel host.Adj := by
  letI : DecidablePred (λ e : Sym2 V => e ∈ (hostEdges : Set (Sym2 V))) :=
    λ e ↦ inferInstanceAs (Decidable (e ∈ hostEdges))
  unfold host
  infer_instance

lemma host_size : host.edgeSet.ncard < 2 * 18 - 2 := by
  have h : host.edgeSet.ncard ≤ hostEdges.card := by
    rw [← Set.ncard_coe_finset]
    apply Set.ncard_le_ncard (ht := Set.toFinite _)
    rw [host, SimpleGraph.edgeSet_fromEdgeSet]
    exact Set.sdiff_subset
  exact lt_of_le_of_lt h (by decide)

def adjacencyMasks : Array ℕ := #[26880, 135192, 152, 1094, 3078, 2368, 680, 1348, 673, 2368, 152, 561, 90114, 167937, 167937, 90112, 167936, 90114]
def hostAdj (a b : V) : Bool := (adjacencyMasks[a.val]!).testBit b.val

lemma hostAdj_sound : ∀ a b, hostAdj a b = true → host.Adj a b := by
  decide +kernel

def leaf {k : ℕ} {side : Bool} (t : List V) (c : List V := 0 :: 1 :: t)
    (hlen : c.length = k + 1 := by decide)
    (hd : c.Nodup := by decide +kernel)
    (h0 : posV (k := k) c 0 = 0 := by decide)
    (h1 : posV (k := k) c 1 = 1 := by decide)
    (hs : (rangeF (k + 1)).all (λ i ↦ decide (inside side (posV c i))) := by decide +kernel)
    (he : (rangeF (k + 1)).all (λ i ↦ i == 0 || hostAdj (posV c i) (posV c (i + 1))) := by decide +kernel) :
    Cert k side host := by
  apply Cert.done
  refine ⟨posV c, vertexAt_inj c hlen hd, h0, h1, ?_, ?_⟩
  · intro i
    exact of_decide_eq_true (List.all_eq_true.mp hs i (inF i))
  · intro i hi
    have h := List.all_eq_true.mp he i (inF i)
    exact hostAdj_sound _ _ (by simpa [hi] using h)

private abbrev LP := Cert 11 false host
private abbrev RP := Cert 7 true host

def lr2 : LP :=
  leaf [3, 10, 4, 2, 7, 6, 9, 11, 5, 8]
def lr3 : LP :=
  leaf [3, 10, 4, 2, 7, 8, 5, 6, 9, 11]
def lr4 : LP :=
  leaf [3, 10, 7, 2, 4, 11, 9, 6, 5, 8]
def lr5 : LP :=
  leaf [4, 2, 7, 10, 3, 6, 9, 11, 5, 8]
def lr7 : LP :=
  leaf [4, 10, 3, 2, 7, 8, 5, 6, 9, 11]
def lr9 : LP :=
  leaf [4, 2, 3, 10, 7, 8, 5, 6, 9, 11]
def lr10 : LP :=
  leaf [3, 2, 7, 10, 4, 11, 9, 6, 5, 8]
def lr11 : LP :=
  leaf [4, 2, 3, 10, 7, 6, 9, 11, 5, 8]
def lr12 : LP :=
  leaf [4, 10, 7, 2, 3, 6, 9, 11, 5, 8]
def lr13 : LP :=
  leaf [3, 10, 4, 2, 7, 6, 5, 8, 9, 11]
def lr14 : LP :=
  leaf [3, 10, 4, 2, 7, 6, 9, 8, 5, 11]
def lr15 : LP :=
  leaf [4, 2, 7, 10, 3, 6, 9, 8, 5, 11]
def lr16 : LP :=
  leaf [3, 10, 4, 2, 7, 6, 5, 11, 9, 8]
def lr17 : LP :=
  leaf [3, 10, 4, 2, 7, 8, 9, 6, 5, 11]
def lr18 : LP :=
  leaf [3, 10, 7, 2, 4, 11, 5, 6, 9, 8]
def lr19 : LP :=
  leaf [4, 2, 7, 10, 3, 6, 5, 11, 9, 8]
def lr22 : LP :=
  leaf [4, 10, 3, 2, 7, 6, 9, 8, 5, 11]
def lr23 : LP :=
  leaf [4, 2, 3, 10, 7, 6, 9, 8, 5, 11]
def lr24 : LP :=
  leaf [4, 10, 7, 2, 3, 6, 9, 8, 5, 11]
def lr27 : LP :=
  leaf [4, 10, 3, 2, 7, 8, 9, 6, 5, 11]
def lr29 : LP :=
  leaf [4, 2, 3, 10, 7, 8, 9, 6, 5, 11]
def lr30 : LP :=
  leaf [3, 2, 7, 10, 4, 11, 5, 6, 9, 8]
def lr31 : LP :=
  leaf [4, 2, 3, 10, 7, 6, 5, 11, 9, 8]
def lr32 : LP :=
  leaf [4, 10, 7, 2, 3, 6, 5, 11, 9, 8]
def lr33 : LP :=
  leaf [4, 10, 3, 2, 7, 6, 5, 8, 9, 11]
def lr34 : LP :=
  leaf [4, 2, 3, 10, 7, 6, 5, 8, 9, 11]
def lb6 : LP :=
  .cut 1 4 (leaf [4, 10, 3, 2, 7, 6, 9, 11, 5, 8]) lr2
def lb9 : LP :=
  .cut 1 3 (leaf [3, 2, 4, 10, 7, 8, 5, 6, 9, 11]) lr9
def lb15 : LP :=
  .cut 1 3 (leaf [3, 2, 4, 10, 7, 6, 9, 11, 5, 8]) lr11
def lb20 : LP :=
  .cut 7 10 (.cut 5 11 (.cut 4 10 (.cut 2 4 (.cut 6 7 lb15 (.cut 1 4 lr12 lr10)) (.cut 3 6 lr12 lr10)) (.cut 6 7 lr11 lr5)) (.cut 4 10 (.cut 2 4 lb9 (.cut 1 3 lr10 lr7)) lr9)) (.cut 5 11 lb6 (.cut 1 4 lr7 lr3))
def lb38 : LP :=
  .cut 5 8 (.cut 9 11 (.cut 4 10 (.cut 0 11 (.cut 6 7 lr13 lr3) (.cut 6 7 lr16 lr18)) (.cut 0 11 (leaf [4, 2, 7, 10, 3, 6, 5, 8, 9, 11]) lr19)) (.cut 4 10 (.cut 6 7 lr14 lr17) lr15)) (.cut 9 11 (.cut 4 10 (.cut 6 7 lr16 (.cut 0 11 lr17 lr18)) lr19) (.cut 4 10 lr17 lr18))
def lb40 : LP :=
  .cut 1 4 lr22 lr14
def lb44 : LP :=
  .cut 1 3 (leaf [3, 2, 4, 10, 7, 6, 9, 8, 5, 11]) lr23
def lb50 : LP :=
  .cut 1 4 (leaf [4, 10, 3, 2, 7, 6, 5, 11, 9, 8]) lr16
def lb53 : LP :=
  .cut 1 3 (leaf [3, 2, 4, 10, 7, 8, 9, 6, 5, 11]) lr29
def lb56 : LP :=
  .cut 6 7 lr31 lr19
def lb57 : LP :=
  .cut 3 6 lr32 lr30
def lb59 : LP :=
  .cut 1 3 (leaf [3, 2, 4, 10, 7, 6, 5, 11, 9, 8]) lr31
def lb83 : LP :=
  .cut 4 10 (.cut 2 4 (.cut 0 11 (.cut 6 7 (.cut 1 3 (leaf [3, 2, 4, 10, 7, 6, 5, 8, 9, 11]) lr34) lb9) (.cut 6 7 lb59 (.cut 1 3 lr30 lr19))) (.cut 0 11 (.cut 3 6 (leaf [4, 10, 7, 2, 3, 6, 5, 8, 9, 11]) lr33) lb57)) (.cut 0 11 (.cut 6 7 lr34 lr9) lb56)
def lb86 : LP :=
  .cut 5 8 (.cut 7 10 (.cut 9 11 lb83 (.cut 4 10 (.cut 2 4 (.cut 6 7 lb44 lb53) (.cut 3 6 lr24 lr22)) (.cut 6 7 lr23 lr29))) (.cut 9 11 (.cut 0 11 (.cut 1 4 lr33 lr13) lb50) lb40)) (.cut 7 10 (.cut 9 11 (.cut 4 10 (.cut 2 4 (.cut 6 7 lb59 (.cut 1 4 lr32 lr30)) lb57) lb56) (.cut 4 10 (.cut 2 4 lb53 (.cut 1 3 lr30 lr27)) lr29)) (.cut 9 11 lb50 (.cut 1 4 lr27 lr17)))
def lb88 : LP :=
  .cut 2 3 (.cut 5 6 lb86 (.cut 7 10 (.cut 4 10 (.cut 2 4 (.cut 0 11 lb44 lb15) (.cut 0 11 lr24 lr12)) (.cut 0 11 lr23 lr11)) (.cut 0 11 lb40 lb6))) (.cut 5 6 lb38 (.cut 4 10 (.cut 0 11 lr14 lr2) (.cut 0 11 lr15 lr5)))
def lb89 : LP :=
  .cut 8 9 lb88 (.cut 2 3 lb20 (.cut 5 11 (.cut 4 10 (.cut 6 7 lr2 (.cut 0 11 lr3 lr4)) lr5) (.cut 4 10 lr3 lr4)))
lemma leftChecked : check [] [] lb89 := by decide +kernel
lemma leftPath {R : SimpleGraph V} (h : ¬ HasP3 R) :
    Nonempty (Pth 11 false (host \ R)) :=
  check_sound h lb89 (by simp) (by simp) leftChecked
def rr4 : RP :=
  leaf [12, 16, 17, 14, 15, 13]
def rr8 : RP :=
  leaf [17, 14, 12, 16, 15, 13]
def rr10 : RP :=
  leaf [12, 13, 17, 16, 15, 14]
def rr12 : RP :=
  leaf [12, 14, 15, 16, 17, 13]
def rr14 : RP :=
  leaf [12, 14, 17, 16, 15, 13]
def rb16 : RP :=
  .cut 13 15 (.cut 1 12 (.cut 0 14 (.cut 14 17 (.cut 12 13 (leaf [12, 13, 15, 16, 17, 14]) rr14) (.cut 12 13 rr10 rr12)) rr14) (.cut 0 14 (leaf [17, 16, 15, 13, 12, 14]) rr8)) (.cut 1 12 (.cut 0 14 rr10 rr12) (leaf [17, 16, 15, 14, 12, 13]))
def rb18 : RP :=
  .cut 15 16 (.cut 16 17 rb16 (.cut 13 15 (.cut 1 12 (.cut 0 14 (leaf [12, 16, 15, 13, 17, 14]) (leaf [12, 16, 15, 14, 17, 13])) (.cut 0 14 (leaf [17, 13, 15, 16, 12, 14]) rr8)) (leaf [17, 14, 15, 16, 12, 13]))) (.cut 1 12 (.cut 0 14 (.cut 13 17 (leaf [12, 16, 17, 13, 15, 14]) rr4) rr4) (.cut 0 14 (leaf [17, 16, 12, 13, 15, 14]) (leaf [17, 16, 12, 14, 15, 13])))
lemma rightChecked : check [] [] rb18 := by decide +kernel
lemma rightPath {R : SimpleGraph V} (h : ¬ HasP3 R) :
    Nonempty (Pth 7 true (host \ R)) :=
  check_sound h rb18 (by simp) (by simp) rightChecked

def li (i : Fin 18) : Fin 12 :=
  ⟨(12 - i.val) % 12, Nat.mod_lt _ (by decide)⟩

def ri (i : Fin 18) : Fin 8 :=
  ⟨(i.val - 10) % 8, Nat.mod_lt _ (by decide)⟩

lemma left_index_inj : ∀ (i j : Fin 18), i.val < 12 → j.val < 12 →
    li i = li j → i = j := by decide +kernel

lemma right_index_inj : ∀ (i j : Fin 18), 12 ≤ i.val → 12 ≤ j.val →
    ri i = ri j → i = j := by decide +kernel

lemma right_internal : ∀ i : Fin 18, 12 ≤ i.val →
    ri i ≠ 0 ∧ ri i ≠ 1 := by decide +kernel

lemma left_step : ∀ i : Fin 18, i.val < 11 →
    (i + 1).val < 12 ∧ li (i + 1) ≠ 0 ∧ li (i + 1) + 1 = li i := by
  decide +kernel

lemma right_step : ∀ i : Fin 18, 12 ≤ i.val → i.val < 17 →
    12 ≤ (i + 1).val ∧ ri i + 1 = ri (i + 1) := by
  decide +kernel

def glue {G : SimpleGraph V} (a : Pth 11 false G) (b : Pth 7 true G)
    (i : Fin 18) : V :=
  if i.val < 12 then a.idx (li i) else b.idx (ri i)

lemma opposite_disjoint {G : SimpleGraph V} (a : Pth 11 false G)
    (b : Pth 7 true G) {i j : Fin 18} (hj : 12 ≤ j.val) :
    a.idx (li i) ≠ b.idx (ri j) := by
  intro h
  have ha : (a.idx (li i)).val < 12 := a.support _
  have hb : (b.idx (ri j)).val < 2 ∨ 12 ≤ (b.idx (ri j)).val :=
    b.support _
  have hab : (b.idx (ri j)).val < 2 := by
    rw [h] at ha
    omega
  have hb01 : b.idx (ri j) = 0 ∨ b.idx (ri j) = 1 := by
    have hv : (b.idx (ri j)).val = 0 ∨ (b.idx (ri j)).val = 1 := by
      omega
    exact hv.imp extF extF
  have hj0 := right_internal j hj
  exact hb01.elim (λ q ↦ hj0.1 (b.inj (q.trans b.zero.symm)))
    (λ q ↦ hj0.2 (b.inj (q.trans b.one.symm)))

lemma glue_inj {G : SimpleGraph V} (a : Pth 11 false G) (b : Pth 7 true G) :
    injF (glue a b) := by
  intro i j h
  by_cases hi : i.val < 12 <;> by_cases hj : j.val < 12
  · exact left_index_inj i j hi hj (a.inj (by simpa [glue, hi, hj] using h))
  · exact False.elim (opposite_disjoint a b (i := i) (j := j) (by omega) (by simpa [glue, hi, hj] using h))
  · exact False.elim (opposite_disjoint a b (i := j) (j := i) (by omega) (by simpa [glue, hi, hj] using h.symm))
  · exact right_index_inj i j (by omega) (by omega) (b.inj (by simpa [glue, hi, hj] using h))

lemma glue_adj {G : SimpleGraph V} (a : Pth 11 false G) (b : Pth 7 true G)
    (i : Fin 18) : G.Adj (glue a b i) (glue a b (i + 1)) := by
  by_cases hi : i.val < 11
  · obtain ⟨hs, hn, he⟩ := left_step i hi
    have hi' : i.val < 12 := by omega
    simpa [glue, hi', hs, he] using (a.adj _ hn).symm
  by_cases h11 : i = 11
  · subst i
    change G.Adj (a.idx 1) (b.idx 2)
    rw [a.one, ← b.one]
    exact b.adj 1 (by decide)
  by_cases h17 : i = 17
  · subst i
    change G.Adj (b.idx 7) (a.idx 0)
    rw [a.zero, ← b.zero]
    exact b.adj 7 (by decide)
  have h11' : i.val ≠ 11 := λ h ↦ h11 (extF h)
  have h17' : i.val ≠ 17 := λ h ↦ h17 (extF h)
  have h12 : 12 ≤ i.val := by omega
  have h17lt : i.val < 17 := by omega
  obtain ⟨hs, he⟩ := right_step i h12 h17lt
  have hnot : ¬ i.val < 12 := by omega
  have hsnot : ¬ (i + 1).val < 12 := by omega
  simpa [glue, hnot, hsnot, he] using b.adj _ (right_internal i h12).1

lemma host_arrows : Arrows host 18 := by
  intro R _
  by_cases hr : HasP3 R
  · exact Or.inl hr
  · obtain ⟨a⟩ := leftPath hr
    obtain ⟨b⟩ := rightPath hr
    exact Or.inr (cycle_sound (glue a b) (glue_inj a b) (glue_adj a b))

lemma ramsey_eq_of_arrows {n : ℕ} {G : SimpleGraph (Fin n)} (h : Arrows G n) :
    ramsey n = n := by
  have htop : n ∈ {N : ℕ | Arrows (⊤ : SimpleGraph (Fin N)) n} := by
    intro R _
    rcases h (R ⊓ G) inf_le_right with hred | hcycle
    · obtain ⟨v, a, b, hab, hva, hvb⟩ := hred
      exact Or.inl ⟨v, a, b, hab, hva.1, hvb.1⟩
    · refine Or.inr ?_
      obtain ⟨f, hf, hcycle⟩ := hcycle
      refine ⟨f, hf, λ i hi ↦ ?_⟩
      have he := hcycle i hi
      exact ⟨he.1.ne, λ hr ↦ he.2 ⟨hr, he.1⟩⟩
  apply le_antisymm (Nat.sInf_le htop)
  apply le_csInf ⟨n, htop⟩
  intro m hm
  have hc : HasCycle n ((⊤ : SimpleGraph (Fin m)) \ ⊥) := by
    rcases hm (⊥ : SimpleGraph (Fin m)) bot_le with hred | hc
    · obtain ⟨_, _, _, _, h, _⟩ := hred
      exact False.elim (SimpleGraph.bot_adj _ _ |>.mp h)
    · exact hc
  obtain ⟨f, hf, _⟩ := hc
  simpa using Fintype.card_le_of_injective (λ i : Fin n => f i.val)
    (λ i j hij ↦ extF (hf i.isLt j.isLt hij))

lemma ramsey_size_le {n : ℕ} {G : SimpleGraph (Fin n)} (h : Arrows G n) :
    a n ≤ G.edgeSet.ncard := by
  unfold a
  rw [ramsey_eq_of_arrows h]
  exact Nat.sInf_le ⟨G, rfl, h⟩

end CycleCertificate

open CycleCertificate in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a391721.main) := by
  intro h
  exact (not_lt_of_ge (h 18 (by decide) ▸ ramsey_size_le host_arrows)) host_size
