import OMAReductions.R_arxiv_1908_05879_R1_H2_R3_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_arxiv_1908_05879_R1_H2_R3_H1_R1_H1
open SimpleGraph Finset OMA.R_arxiv_1908_05879_R1_H2_R3

noncomputable def Side {V : Type} (G : SimpleGraph V) (A : Finset V) (a b : V) : Finset V :=
  by classical exact A.filter fun x => G.dist a x + 1 = G.dist b x

noncomputable def Sub {V : Type} (G : SimpleGraph V) (A : Finset V) (a u : V) : Finset V :=
  by classical exact A.filter fun x => G.dist a u + G.dist u x = G.dist a x

def Ground {V : Type} (G : SimpleGraph V) (A : Finset V) (a : V) : Prop :=
  a ∈ A ∧ ∀ x ∈ A, ∀ y, G.dist a y + G.dist y x = G.dist a x → y ∈ A

def Height {V : Type} (G : SimpleGraph V) (A : Finset V) (a : V) (h : ℕ) : Prop :=
  (∀ x ∈ A, G.dist a x ≤ h) ∧ ∃ x ∈ A, G.dist a x = h

def ED {V : Type} (G : SimpleGraph V) (A : Finset V) (a : V) (W : Finset V) : Prop :=
  ∀ x ∈ A, ∀ y ∈ A, G.dist a x = G.dist a y →
    W.val.map (G.dist x) = W.val.map (G.dist y) → x = y

def Feas {V : Type} (G : SimpleGraph V) (A : Finset V) (a : V) : Prop :=
  ∃ W ⊆ A, ED G A a W

def Cheap {V : Type} (G : SimpleGraph V) (A : Finset V) (a : V) (h : ℕ) (W : Finset V) : Prop :=
  W ⊆ A ∧ a ∉ W ∧ ED G A a W ∧ (∃ x ∈ W, G.dist a x = h) ∧
    W.card + h ≤ A.card ∧ (h + 1 < A.card → W.card + h < A.card)

def Active {V : Type} (G : SimpleGraph V) (A : Finset V) (a : V) (h : ℕ) (W : Finset V) : Prop :=
  W ⊆ A ∧ ED G A a W ∧ ∃ x ∈ W, G.dist a x = h

def Cut {V : Type} (G : SimpleGraph V) (A : Finset V) (a b : V) (i : ℕ) : Prop :=
  b ∈ A ∧ G.Adj a b ∧ Height G (Side G A a b) a (i + 1) ∧ Height G (Side G A b a) b i

def Fork {V : Type} (G : SimpleGraph V) (A : Finset V) (a : V) (i : ℕ) : Prop :=
  ∃ b, Cut G A a b i

def armBase (n k : ℕ) : ℕ := if n ≤ k + 1 then 1 else n - k - 1

noncomputable def armProf {V : Type} (G : SimpleGraph V) (b : V) (k : ℕ) (U : Finset V) : ℕ × ℕ :=
  ((U.val.map (G.dist b)).count k, (U.val.map (G.dist b)).count (k - 1))

@[simp] private lemma mem_Side {V : Type} {G : SimpleGraph V} {A : Finset V} {a b x : V} :
    x ∈ Side G A a b ↔ x ∈ A ∧ G.dist a x + 1 = G.dist b x := by
  unfold Side; exact mem_filter

@[simp] private lemma mem_Sub {V : Type} {G : SimpleGraph V} {A : Finset V} {a u x : V} :
    x ∈ Sub G A a u ↔ x ∈ A ∧ G.dist a u + G.dist u x = G.dist a x := by
  unfold Sub; exact mem_filter

private lemma Side_eq_filter {V : Type} (G : SimpleGraph V) (A : Finset V) (a b : V) :
    Side G A a b = Finset.filter (fun x => G.dist a x + 1 = G.dist b x) A := by
  ext x; simp

private lemma count_shift_succ {V : Type} {G : SimpleGraph V} {b q : V} {U B : Finset V}
    (hU : U ⊆ Side G B q b) (i : ℕ) :
    (U.val.map (G.dist b)).count (i + 1) = (U.val.map (G.dist q)).count i := by
  rw [Multiset.count_map, Multiset.count_map]
  congr 1; apply Multiset.filter_congr; intro w hw
  have := (mem_Side.mp (hU hw)).2; omega

private lemma side_join {V : Type} {G : SimpleGraph V} (T : G.IsTree) {c b : V}
    (e : G.Adj c b) (S : Finset V) :
    Disjoint (Side G S c b) (Side G S b c) ∧
    (Side G S c b).card + (Side G S b c).card = S.card := by
  have j := join T e S
  rw [← Side_eq_filter, ← Side_eq_filter] at j
  exact ⟨j.1, j.2.1⟩

private lemma side_restrictG {V : Type} {G : SimpleGraph V} (T : G.IsTree) {c b : V} {S : Finset V}
    (e : G.Adj c b) (gs : Ground G S c) (hb : b ∈ S) :
    Ground G (Side G S c b) c ∧ Ground G (Side G S b c) b := by
  have r := restrictG T e gs hb
  dsimp only at r
  rwa [← Side_eq_filter, ← Side_eq_filter] at r

private lemma side_restrictF {V : Type} {G : SimpleGraph V} (T : G.IsTree) {c b : V} {S : Finset V}
    (e : G.Adj c b) (fs : Feas G S c) :
    Feas G (Side G S c b) c ∧ Feas G (Side G S b c) b := by
  have r := restrictF T e fs
  dsimp only at r
  rwa [← Side_eq_filter, ← Side_eq_filter] at r

private lemma side_combine_active {V : Type} {G : SimpleGraph V} (T : G.IsTree) {c b : V}
    {S W U : Finset V} {k : ℕ}
    (e : G.Adj c b) (d : Disjoint W U)
    (hW : W ⊆ Side G S c b) (hU : U ⊆ Side G S b c)
    (hedW : ED G (Side G S c b) c W) (hactU : Active G (Side G S b c) b k U)
    (hlow : ∀ x ∈ Side G S c b, G.dist c x ≤ k)
    (hhigh : ∀ x ∈ Side G S b c, G.dist b x ≤ k) :
    Active G S c (k + 1) (W.disjUnion U d) := by
  obtain ⟨_, hedU, a, haU, hda⟩ := hactU
  let A := W.disjUnion U d
  have hA_sub : A ⊆ S := by
    intro z hz; rcases mem_disjUnion.mp hz with hz1 | hz2
    · exact (mem_Side.mp (hW hz1)).1
    · exact (mem_Side.mp (hU hz2)).1
  have haA : a ∈ A := mem_disjUnion.mpr (.inr haU)
  have hadist := (mem_Side.mp (hU haU)).2
  have hW' : W ⊆ Finset.filter (fun v => G.dist c v + 1 = G.dist b v) S := by
    rwa [← Side_eq_filter]
  have hU' : U ⊆ Finset.filter (fun v => G.dist b v + 1 = G.dist c v) S := by
    rwa [← Side_eq_filter]
  have hedW' : ED G (Finset.filter (fun v => G.dist c v + 1 = G.dist b v) S) c W := by
    rwa [← Side_eq_filter]
  have hedU' : ED G (Finset.filter (fun v => G.dist b v + 1 = G.dist c v) S) b U := by
    rwa [← Side_eq_filter]
  have hedA := combine T e d hW' hU' hedW' hedU' (by
    intro x hx y hy hxy heq
    rw [← Side_eq_filter] at hx hy
    have hfar : G.dist x a = G.dist c x + (k + 1) := by
      have := across T e (mem_Side.mp hx).2 hadist; omega
    have hbound : ∀ z ∈ A, G.dist y z ≤ G.dist c x + k := by
      intro z hz; rcases mem_disjUnion.mp hz with hz1 | hz2
      · have htri := T.connected.dist_triangle (u := y) (v := c) (w := z)
        rw [SimpleGraph.dist_comm (u := y) (v := c)] at htri
        have := hlow z (hW hz1); omega
      · have htri := T.connected.dist_triangle (u := y) (v := b) (w := z)
        rw [SimpleGraph.dist_comm (u := y) (v := b)] at htri
        have := (mem_Side.mp hy).2; have := hhigh z (hU hz2); omega
    have := far_eq T ⟨a, haA, hfar⟩ hbound heq; omega)
  exact ⟨hA_sub, hedA, a, haA, by omega⟩

private lemma armBase_step {n₁ n₂ m w : ℕ} (h1 : 1 ≤ n₁) (h2 : m + 1 ≤ n₂)
    (hw1 : w < n₁) (hw2 : 1 < n₁ → w + 1 < n₁) :
    w + armBase n₂ m ≤ armBase (n₁ + n₂) (m + 1) := by
  unfold armBase; split_ifs <;> omega

private lemma sub_self {V : Type} (G : SimpleGraph V) (B : Finset V) (b : V) :
    Sub G B b b = B := by
  ext x; simp

private lemma sub_step {V : Type} {G : SimpleGraph V} (T : G.IsTree) {B : Finset V} {b q u : V}
    (eq : G.Adj b q) (hu : u ∈ Side G B q b) :
    Sub G (Side G B q b) q u = Sub G B b u := by
  have huq := (mem_Side.mp hu).2
  ext x; simp only [mem_Sub, mem_Side]
  constructor
  · rintro ⟨⟨hxB, _⟩, _⟩; exact ⟨hxB, by omega⟩
  · rintro ⟨hxB, _⟩
    have := T.connected.dist_triangle (u := q) (v := u) (w := x)
    have hxq : G.dist q x + 1 = G.dist b x := by rcases dirs T eq x with h1 | h2 <;> omega
    exact ⟨⟨hxB, hxq⟩, by omega⟩

theorem h1_proof : OMA.R_arxiv_1908_05879_R1_H2_R3_H1_R1.H1 := by
  intro V _ G B b k
  change G.IsTree → Ground G B b → 0 < k → Height G B b k → Feas G B b →
    (∀ A : Finset V, A.card < B.card → ∀ a i, Ground G A a → Height G A a (i + 1) →
      Feas G A a → ∃ W, Cheap G A a (i + 1) W) →
    (∀ u ∈ B, ∀ i, 0 < i → G.dist b u + (i + 1) = k → ¬ Fork G (Sub G B b u) u i) →
    ∃ U U' : Finset V, Active G B b k U ∧ Active G B b k U' ∧
      U.card ≤ armBase B.card k ∧ U'.card ≤ armBase B.card k + 1 ∧
      armProf G b k U ≠ armProf G b k U'
  intro hT hgb hk hht hfb hsmall hnofork
  induction k generalizing B b with
  | zero => omega
  | succ m ih =>
    by_cases hm : m = 0
    · subst hm
      obtain ⟨U, hUB, hbU, hres, ⟨w₀, hw₀, hdw₀⟩, _, hcard1⟩ := short hT hgb hht hfb rfl
      have hedU : ED G B b U := fun x hx y hy _ he => hres x hx y hy he
      let U' := U.cons b hbU
      have hU'B : U' ⊆ B := by
        intro x hx; rcases mem_cons.mp hx with rfl | hx'; exact hgb.1; exact hUB hx'
      have hedU' : ED G B b U' := by
        intro x hx y hy hd he
        apply hedU x hx y hy hd
        change (b ::ₘ U.val).map (G.dist x) = (b ::ₘ U.val).map (G.dist y) at he
        rw [Multiset.map_cons, Multiset.map_cons, SimpleGraph.dist_comm (u := x) (v := b),
          SimpleGraph.dist_comm (u := y) (v := b), hd] at he
        exact (Multiset.cons_inj_right _).mp he
      have hb_base : 1 ≤ armBase B.card 1 := by unfold armBase; split_ifs <;> omega
      have hc0_U : (U.val.map (G.dist b)).count 0 = 0 := by
        rw [Multiset.count_eq_zero]; intro hmem
        obtain ⟨z, hz, hdz⟩ := Multiset.mem_map.mp hmem
        exact hbU ((hT.connected.dist_eq_zero_iff.mp hdz) ▸ hz)
      have hc0_U' : (U'.val.map (G.dist b)).count 0 ≠ 0 :=
        (Multiset.count_pos.mpr (Multiset.mem_map.mpr ⟨b, mem_cons_self b U, SimpleGraph.dist_self⟩)).ne'
      have hU'_card : U'.card = 2 := by change (U.cons b hbU).card = 2; rw [card_cons, hcard1]
      have hprof_ne : armProf G b 1 U ≠ armProf G b 1 U' := by
        intro heq; have h2 := congrArg Prod.snd heq; dsimp [armProf] at h2
        rw [hc0_U] at h2; exact hc0_U' h2.symm
      refine ⟨U, U', ⟨hUB, hedU, w₀, hw₀, hdw₀⟩,
        ⟨hU'B, hedU', w₀, mem_cons.mpr (.inr hw₀), hdw₀⟩, ?_, ?_, hprof_ne⟩
      · rw [hcard1]; exact hb_base
      · rw [hU'_card]; exact Nat.succ_le_succ hb_base
    · have hm_pos : 0 < m := by omega
      obtain ⟨v, hvB, hdv⟩ := hht.2
      obtain ⟨q, hqB, heq, hqv⟩ := launch hT hgb hvB (by omega)
      obtain ⟨hgb_side, hgq_side⟩ := side_restrictG hT heq hgb hqB
      obtain ⟨hfb_side, hfq_side⟩ := side_restrictF hT heq hfb
      have hht_q : Height G (Side G B q b) q m :=
        ⟨fun y hy => by have := hht.1 y (mem_Side.mp hy).1; have := (mem_Side.mp hy).2; omega,
         v, mem_Side.mpr ⟨hvB, hqv⟩, by omega⟩
      have hlow_b : ∀ x ∈ Side G B b q, G.dist b x ≤ m := by
        intro x hx; by_contra hgt
        have hxb : G.dist b x = m + 1 := by have := hht.1 x (mem_Side.mp hx).1; omega
        have hnf := hnofork b hgb.1 m hm_pos (by simp)
        rw [sub_self] at hnf
        exact hnf ⟨q, hqB, heq, ⟨fun z hz => hht.1 z (mem_Side.mp hz).1, x, hx, hxb⟩, hht_q⟩
      obtain ⟨hd_bq, hcard_bq⟩ := side_join hT heq B
      have hcard_b_pos : 1 ≤ (Side G B b q).card := Finset.card_pos.mpr ⟨b, hgb_side.1⟩
      have hcard_q_ge : m + 1 ≤ (Side G B q b).card := width hT hgq_side hht_q
      obtain ⟨l₀, hl₀⟩ := height_some G hgb_side
      obtain ⟨Wb, hWb_sub, _, hed_Wb, hWb_lt, hWb_lt2⟩ := low_rest hT hgb_side hl₀ (by
        intro _; cases l₀ with
        | zero => omega
        | succ i₀ => exact hsmall _ (by omega) b i₀ hgb_side hl₀ hfb_side)
      have hnofork_q : ∀ u ∈ Side G B q b, ∀ i, 0 < i → G.dist q u + (i + 1) = m →
          ¬ Fork G (Sub G (Side G B q b) q u) u i := by
        intro u huBq i hi hdu
        rw [sub_step hT heq huBq]
        have hu := mem_Side.mp huBq
        exact hnofork u hu.1 i hi (by omega)
      obtain ⟨Uq, Uq', hact_q, hact_q', hcard_Uq, hcard_Uq', hprof_q_ne⟩ :=
        ih (Side G B q b) q hgq_side hm_pos hht_q hfq_side
          (fun A hA => hsmall A (by omega)) hnofork_q
      have hlift : ∀ U₀, Active G (Side G B q b) q m U₀ →
          ∃ A, Active G B b (m + 1) A ∧ A.card = Wb.card + U₀.card ∧
            armProf G b (m + 1) A =
              ((Wb.val.map (G.dist b)).count (m + 1) + (armProf G q m U₀).1,
               (Wb.val.map (G.dist b)).count m + (armProf G q m U₀).2) := by
        intro U₀ hact₀
        have hd : Disjoint Wb U₀ := hd_bq.mono hWb_sub hact₀.1
        refine ⟨Wb.disjUnion U₀ hd,
          side_combine_active hT heq hd hWb_sub hact₀.1 hed_Wb hact₀ hlow_b hht_q.1,
          card_disjUnion _ _ _, ?_⟩
        have hval : (Wb.disjUnion U₀ hd).val = Wb.val + U₀.val := rfl
        ext
        · dsimp [armProf]; rw [hval, Multiset.map_add, Multiset.count_add, count_shift_succ hact₀.1 m]
        · dsimp [armProf]
          have hm_eq : m = (m - 1) + 1 := by omega
          conv_lhs => rw [hval, Multiset.map_add, Multiset.count_add, hm_eq,
            count_shift_succ hact₀.1 (m - 1)]
          simp [← hm_eq]
      obtain ⟨U, hact_U, hcard_U_eq, hprof_U⟩ := hlift Uq hact_q
      obtain ⟨U', hact_U', hcard_U'_eq, hprof_U'⟩ := hlift Uq' hact_q'
      have hstep := armBase_step hcard_b_pos hcard_q_ge hWb_lt hWb_lt2
      rw [hcard_bq] at hstep
      have hprof_ne : armProf G b (m + 1) U ≠ armProf G b (m + 1) U' := by
        intro heq; rw [hprof_U, hprof_U'] at heq
        have h1 := congrArg Prod.fst heq; have h2 := congrArg Prod.snd heq
        dsimp at h1 h2; apply hprof_q_ne; ext <;> omega
      exact ⟨U, U', hact_U, hact_U', by omega, by omega, hprof_ne⟩

end OMA.P_arxiv_1908_05879_R1_H2_R3_H1_R1_H1

theorem OMA.solution : OMA.R_arxiv_1908_05879_R1_H2_R3_H1_R1.H1 :=
  OMA.P_arxiv_1908_05879_R1_H2_R3_H1_R1_H1.h1_proof
