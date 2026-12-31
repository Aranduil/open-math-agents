import OMAReductions.R_BergeFulkersonConjecture_berge_fulkerson_conjecture_variants_fan_raspaud_R3_H2_R1_H2_R1
import Mathlib

/-!
This is a small finite case. No such graph exists, because every triangle-free
bridgeless cubic graph on at most 8 vertices is 3-edge-colourable, which is a
well-known fact. This says nothing about the conjecture for larger graphs.
The argument below does not need bridgelessness.
-/

namespace SmallCubicColouring

open SimpleGraph Finset BergeFulkersonConjecture

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

def Free : Prop := ¬ ∃ a b d : V, G.Adj a b ∧ G.Adj b d ∧ G.Adj d a

def Colourable : Prop := ∃ c : Sym2 V → Fin 3, ∀ v w z, G.Adj v w → G.Adj v z →
  c s(v, w) = c s(v, z) → w = z

def hits (S : Finset V) (x : V) : ℕ := ∑ y ∈ S, if G.Adj x y then 1 else 0

omit [DecidableEq V] in
lemma full (hc : IsCubic G) (x : V) : hits G univ x = 3 := by
  rw [hits, sum_boole, Nat.cast_id, ← G.neighborFinset_eq_filter, G.card_neighborFinset_eq_degree, hc]

lemma splitHits (hc : IsCubic G) (S : Finset V) (x : V) :
    hits G S x + hits G Sᶜ x = 3 := by
  unfold hits
  rw [sum_add_sum_compl]
  exact full G hc x

omit [DecidableEq V] in
lemma total (hc : IsCubic G) (S : Finset V) :
    ∑ x, hits G S x = S.card * 3 := by
  unfold hits
  rw [sum_comm]
  have h (y : V) : (∑ x, if G.Adj x y then 1 else 0 : ℕ) = 3 := by
    convert full G hc y using 1
    exact sum_congr rfl fun x _ => if_congr (G.adj_comm x y) rfl rfl
  simp [h]

-- Six incidences from the neighbours of u reach only four other vertices.
lemma squareSet (hc : IsCubic G) (ht : Free G) (n : Fintype.card V = 8) (u : V) :
    ∃ S : Finset V, S.card = 4 ∧ 8 ≤ ∑ x ∈ S, hits G S x := by
  let A := G.neighborFinset u
  have ha : A.card = 3 := (G.card_neighborFinset_eq_degree u).trans (hc u)
  have hu : u ∉ A := by simp [A]
  have hex : ∃ x ∈ Aᶜ.erase u, 1 < hits G A x := by
    by_contra! h
    have hzero : ∑ x ∈ A, hits G A x = 0 := by
      refine sum_eq_zero fun x hx => sum_eq_zero fun y hy => if_neg ?_
      exact fun hxy => ht ⟨u, x, y, (G.mem_neighborFinset _ _).mp hx, hxy,
        ((G.mem_neighborFinset _ _).mp hy).symm⟩
    have hsum := total G hc A
    rw [← sum_add_sum_compl A, hzero, ← add_sum_erase _ _ (mem_compl.mpr hu), ha] at hsum
    have hb := sum_le_sum h
    rw [sum_const, smul_eq_mul, mul_one, card_erase_of_mem (mem_compl.mpr hu),
      card_compl, n, ha] at hb
    have := splitHits G hc A u
    omega
  obtain ⟨x, hx, hx2⟩ := hex
  rw [hits, sum_boole, Nat.cast_id, one_lt_card] at hx2
  obtain ⟨a, ha', b, hb', hab⟩ := hx2
  obtain ⟨haA, hxa⟩ := mem_filter.mp ha'
  obtain ⟨hbA, hxb⟩ := mem_filter.mp hb'
  have hua := (G.mem_neighborFinset _ _).mp haA
  have hub := (G.mem_neighborFinset _ _).mp hbA
  have hux := (mem_erase.mp hx).1.symm
  refine ⟨{u,x,a,b}, by simp [hux, hua.ne, hub.ne, hxa.ne, hxb.ne, hab], ?_⟩
  simp [-Finset.sum_boole, hits, hux, hua.ne, hub.ne, hxa.ne, hxb.ne, hab, hua, hub, hxa, hxb,
    hua.symm, hub.symm, hxa.symm, hxb.symm]
  omega

-- Equal parts have equal internal degree sums, since they share the same cut.
lemma otherSide (hc : IsCubic G) (S : Finset V) (he : Sᶜ.card = S.card) :
    ∑ x ∈ S, hits G S x = ∑ x ∈ Sᶜ, hits G Sᶜ x := by
  have h := total G hc S
  rw [← sum_add_sum_compl S] at h
  have k := sum_congr (s₁ := Sᶜ) rfl (fun x _ => splitHits G hc S x)
  rw [sum_add_distrib, sum_const, smul_eq_mul, he] at k
  omega

-- The two internal neighbours of each vertex must receive opposite labels.
def Labelled (S : Finset V) : Prop :=
  ∃ f : V → Bool, ∀ x ∈ S, hits G S x = 2 ∧
    ∀ y ∈ S, ∀ z ∈ S, G.Adj x y → G.Adj x z → f y = f z → y = z

omit [Fintype V] in
lemma labelCycle (a b c d : V) (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (ab : G.Adj a b) (bc : G.Adj b c) (cd : G.Adj c d) (ad : G.Adj a d)
    (ac : ¬ G.Adj a c) (bd : ¬ G.Adj b d) : Labelled G {a,b,c,d} := by
  have ca := mt (G.adj_comm c a).mp ac
  have db := mt (G.adj_comm d b).mp bd
  refine ⟨fun y => decide (y = a ∨ y = b), ?_⟩
  intro x hx
  constructor
  · simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl <;>
      simp [-Finset.sum_boole, hits, hab, hac, had, hbc, hbd, hcd, ab, bc, cd, ad, ac, bd, ca, db,
        ab.symm, bc.symm, cd.symm, ad.symm]
  · intro y hy z hz hxy hxz he
    simp only [mem_insert, mem_singleton, decide_eq_decide] at hx hy hz he
    have ir (v : V) : ¬ G.Adj v v := G.loopless.irrefl v
    grind

omit [Fintype V] in
lemma labelFour (ht : Free G) (S : Finset V) (hs : S.card = 4)
    (h : 8 ≤ ∑ x ∈ S, hits G S x) : Labelled G S := by
  obtain ⟨a,b,c,d,hab,hac,had,hbc,hbd,hcd,rfl⟩ := card_eq_four.mp hs
  simp [-Finset.sum_boole, hits, hab, hac, had, hbc, hbd, hcd, G.adj_comm b a, G.adj_comm c a,
    G.adj_comm d a, G.adj_comm c b, G.adj_comm d b, G.adj_comm d c] at h
  have tri (x y z : V) : ¬ (G.Adj x y ∧ G.Adj y z ∧ G.Adj x z) :=
    fun t => ht ⟨x, y, z, t.1, t.2.1, t.2.2.symm⟩
  have cases :
      (G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj a d ∧ ¬ G.Adj a c ∧ ¬ G.Adj b d) ∨
      (G.Adj a c ∧ G.Adj b c ∧ G.Adj b d ∧ G.Adj a d ∧ ¬ G.Adj a b ∧ ¬ G.Adj c d) ∨
      (G.Adj a b ∧ G.Adj b d ∧ G.Adj c d ∧ G.Adj a c ∧ ¬ G.Adj a d ∧ ¬ G.Adj b c) := by
    have t₁ := tri a b c
    have t₂ := tri a b d
    have t₃ := tri a c d
    have t₄ := tri b c d
    clear tri hs
    grind (splits := 20) only
  rcases cases with ⟨ab,bc,cd,ad,ac,bd⟩ | ⟨ac,bc,bd,ad,ab,cd⟩ | ⟨ab,bd,cd,ac,ad,bc⟩
  · exact labelCycle G a b c d hab hac had hbc hbd hcd ab bc cd ad ac bd
  · rw [Finset.insert_comm b c]
    exact labelCycle G a c b d hac hab had hbc.symm hcd hbd ac bc.symm bd ad ab cd
  · rw [show ({c,d} : Finset V) = {d,c} from pair_comm c d]
    exact labelCycle G a b d c hab had hac hbd hbc hcd.symm ab bd cd.symm ac ad bc

-- Alternate colours 0 and 1 around each square. Give every crossing edge colour 2.
def tint (S : Finset V) (f : V → Bool) (x y : V) : Fin 3 :=
  if y ∈ S then (if f x = f y then 0 else 1) else 2

lemma tintInj (hc : IsCubic G) (S : Finset V) (f : V → Bool) (x : V)
    (h : hits G S x = 2 ∧
      ∀ y ∈ S, ∀ z ∈ S, G.Adj x y → G.Adj x z → f y = f z → y = z)
    (y z : V) (hy : G.Adj x y) (hz : G.Adj x z)
    (e : tint S f x y = tint S f x z) : y = z := by
  by_cases h₁ : y ∈ S
  · by_cases h₂ : z ∈ S
    · apply h.2 y h₁ z h₂ hy hz
      simp only [tint, if_pos h₁, if_pos h₂] at e
      cases fy : f y <;> cases fz : f z <;> cases fx : f x <;> simp_all
    · simp [tint, h₁, h₂] at e
      split at e <;> contradiction
  · by_cases h₂ : z ∈ S
    · simp [tint, h₁, h₂] at e
      split at e <;> contradiction
    · have k := splitHits G hc S x
      have hle : hits G Sᶜ x ≤ 1 := by omega
      rw [hits, sum_boole, Nat.cast_id, card_le_one] at hle
      exact hle y (mem_filter.mpr ⟨mem_compl.mpr h₁, hy⟩)
        z (mem_filter.mpr ⟨mem_compl.mpr h₂, hz⟩)

lemma eight (hc : IsCubic G) (ht : Free G) (n : Fintype.card V = 8) (u : V) :
    Colourable G := by
  obtain ⟨S, hs, h⟩ := squareSet G hc ht n u
  have ht' : Sᶜ.card = 4 := by rw [card_compl, hs, n]
  obtain ⟨f, hf⟩ := labelFour G ht S hs h
  rw [otherSide G hc S (ht'.trans hs.symm)] at h
  obtain ⟨g, hg⟩ := labelFour G ht Sᶜ ht' h
  let c := fun x y => if x ∈ S then tint S f x y else tint Sᶜ g x y
  have sym : ∀ x y, c x y = c y x := by
    intro x y
    by_cases hx : x ∈ S <;> by_cases hy : y ∈ S <;> simp [c, tint, hx, hy, eq_comm]
  refine ⟨Sym2.lift ⟨c, sym⟩, ?_⟩
  intro x y z hy hz he
  change c x y = c x z at he
  by_cases hx : x ∈ S
  · simp only [c, if_pos hx] at he
    exact tintInj G hc S f x (hf x hx) y z hy hz he
  · simp only [c, if_neg hx] at he
    exact tintInj G hc Sᶜ g x (hg x (mem_compl.mpr hx)) y z hy hz he

-- The neighbourhoods of two adjacent vertices partition the graph. Number each
-- part independently and add the endpoint numbers modulo three.
lemma six (hc : IsCubic G) (ht : Free G) (n : Fintype.card V = 6) (u : V) :
    Colourable G := by
  let A := G.neighborFinset u
  have ha : A.card = 3 := (G.card_neighborFinset_eq_degree u).trans (hc u)
  have hb : Aᶜ.card = 3 := by rw [card_compl, n, ha]
  obtain ⟨v, hv⟩ := card_pos.mp (show 0 < A.card by omega)
  have hB : G.neighborFinset v = Aᶜ := by
    apply eq_of_subset_of_card_le
    · intro w hw
      exact mem_compl.mpr fun hw' => ht ⟨u,v,w,(G.mem_neighborFinset _ _).mp hv,
        (G.mem_neighborFinset _ _).mp hw, ((G.mem_neighborFinset _ _).mp hw').symm⟩
    · rw [hb, G.card_neighborFinset_eq_degree, hc]
  have cross (x y : V) (e : G.Adj x y) : x ∈ A ↔ y ∉ A := by
    constructor
    · exact fun hx hy => ht ⟨u,x,y,(G.mem_neighborFinset _ _).mp hx,e,
        ((G.mem_neighborFinset _ _).mp hy).symm⟩
    · intro hy
      by_contra hx
      rw [← mem_compl, ← hB, G.mem_neighborFinset] at hx hy
      exact ht ⟨v,x,y,hx,e,hy.symm⟩
  let f : A ≃ Fin 3 := Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, ha])
  let g : ↥(Aᶜ : Finset V) ≃ Fin 3 := Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hb])
  let l := fun x : V => if h : x ∈ A then f ⟨x,h⟩ else g ⟨x,mem_compl.mpr h⟩
  have comm : ∀ a b : Fin 3, a + b = b + a := by decide
  have cancel : ∀ a b c : Fin 3, a + b = a + c → b = c := by decide
  refine ⟨Sym2.lift ⟨fun x y => l x + l y, fun x y => comm _ _⟩, ?_⟩
  intro x y z hy hz he
  have eq := cancel (l x) (l y) (l z) he
  have same : y ∉ A ↔ z ∉ A := (cross x y hy).symm.trans (cross x z hz)
  by_cases h : y ∈ A
  · have h' : z ∈ A := by grind
    simp only [l, dif_pos h, dif_pos h'] at eq
    exact congrArg Subtype.val (f.injective eq)
  · simp only [l, dif_neg h, dif_neg (same.mp h)] at eq
    exact congrArg Subtype.val (g.injective eq)

end SmallCubicColouring

theorem OMA.solution : OMA.R_BergeFulkersonConjecture_berge_fulkerson_conjecture_variants_fan_raspaud_R3_H2_R1_H2_R1.H1 := by
  intro V _ _ G _ hlo hhi hev hc _ hno ht
  exfalso
  apply hno
  obtain ⟨u⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card V by omega)
  obtain ⟨k,hk⟩ := hev
  rcases (show Fintype.card V = 6 ∨ Fintype.card V = 8 by omega) with h | h
  · exact SmallCubicColouring.six G hc ht h u
  · exact SmallCubicColouring.eight G hc ht h u
