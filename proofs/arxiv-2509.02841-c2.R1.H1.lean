import OMAReductions.R_arxiv_2509_02841_c2_R1

-- Credit: @Aranduil
-- Source: https://arxiv.org/pdf/2509.02841v3 (Siegl, ladders and the matching criterion in sections 2 and 3)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/874d694b28caf40b1383b13a99059ea19d53ab9c/reductions/arxiv-2509.02841-c2.R1.lean (disjoint pairs and colour swaps by @MonMothma1ABY)

/-!
# Simultaneous matching failures on separated pairs of colours

In each object mark a component with one extra occurrence of the upper
colour b. On the row side such components are single rows. On the graph
side, the two-colour components are paths. A failure is exactly the
availability of a mark. Interchanging colours on the marked component
keeps all other prescribed failures and the inversion number, lowers
the weight by one and turns the mark into a lower-colour mark.

If f(d,r) counts objects of content d with r possible upper marks,
and d' moves one b to the previous colour a, the bijection gives
  (r+1) f(d,r+1) = (r + d'(a) - d'(b)) f(d',r).
The identity also holds for weighted sums of the row counts. Knowing the
total counts at strictly smaller weights thus determines every positive
layer at the current weight. The zero layer is recovered by subtraction
at smaller weights. Iterating this comparison proves the assertion.
-/

open scoped Classical
open Finset
noncomputable section
namespace Flip2509

abbrev W (n : ℕ) := Fin n →₀ ℕ
abbrev Gap (n : ℕ) := Finset (Fin n)

structure Model (X : Type) (n : ℕ) where
  valid : X → Prop
  content : X → W n
  bad : X → Fin n → Prop

variable {X I : Type} {n : ℕ}

def Hits (M : Model X n) (x : X) (S : Gap n) := ∀ j ∈ S, M.bad x j

structure Sweep (M : Model X n) (a b : Fin n) (S : Gap n) (I : Type) where
  win : X → Fin n → Finset I
  turn : X → I → X
  criterion : ∀ x, M.valid x → (M.bad x a ↔ (win x b).Nonempty)
  balance : ∀ x, M.valid x →
    (win x b).card + M.content x a = (win x a).card + M.content x b
  move : ∀ x, M.valid x → ∀ u v : Fin n, ((u = a ∧ v = b) ∨ (u = b ∧ v = a)) →
    ∀ i ∈ win x u,
    let y := turn x i
    M.valid y ∧
    M.content x + Finsupp.single v 1 = M.content y + Finsupp.single u 1 ∧
    win y u = (win x u).erase i ∧ win y v = insert i (win x v) ∧ i ∉ win x v ∧
    turn y i = x ∧ (Hits M x S ↔ Hits M y S)

end Flip2509
end

open scoped Classical
open Finset Filter
noncomputable section
namespace Flip2509
variable {X I : Type} {n : ℕ} [Fintype X]

def fiber (M : Model X n) (d : W n) (S : Gap n) :=
  univ.filter (fun x => M.valid x ∧ M.content x = d ∧ Hits M x S)
def Tally (M : Model X n) (d : W n) (S : Gap n) := (fiber M d S).card

variable {M : Model X n} {a b : Fin n} {S : Gap n}

def layer (F : Sweep M a b S I) (d : W n) (r : ℕ) :=
  (fiber M d S).filter fun x => (F.win x b).card = r

@[simp] lemma mem_layer (F : Sweep M a b S I) (d : W n) (r : ℕ) (x : X) :
    x ∈ layer F d r ↔ (M.valid x ∧ M.content x = d ∧ Hits M x S) ∧ (F.win x b).card = r := by
  simp [layer, fiber]

def shift (a b : Fin n) (d : W n) : W n := d + Finsupp.single a 1 - Finsupp.single b 1

lemma shift_spec (a b : Fin n) (d : W n) (h : 0 < d b) :
    d + Finsupp.single a 1 = shift a b d + Finsupp.single b 1 := by
  unfold shift
  refine (tsub_add_cancel_of_le ?_).symm
  apply le_trans _ (le_self_add : d ≤ d + Finsupp.single a 1)
  intro j
  by_cases hj : b = j
  · subst j
    simpa using (show 1 ≤ d b by omega)
  · simp [hj]

def Return (a b : Fin n) (d : W n) (r : ℕ) (f : W n → ℕ → ℕ) : ℕ :=
  if 0 < d b then f (shift a b d) r * (r + shift a b d a - shift a b d b) else 0

def Layers (T : W n → Gap n → ℕ) (a b : Fin n) (S : Gap n) (f : W n → ℕ → ℕ) :=
  ∀ d, T d S = f d 0 + T d (insert a S) ∧
  (∀ᶠ N in atTop, T d (insert a S) = ∑ r ∈ range N, f d (r+1)) ∧
  ∀ r, f d (r+1) * (r+1) = Return a b d r f

lemma tally_layers [Fintype I] (hab : a ≠ b) (F : Sweep M a b S I) :
    Layers (Tally M) a b S (fun d r => (layer F d r).card) := by
  intro d
  let G := fun x => (F.win x b).card
  have sub : fiber M d (insert a S) = (fiber M d S).filter (fun x => G x ≠ 0) := by
    ext x
    unfold fiber
    rw [mem_filter,mem_filter,mem_filter]
    simp only [mem_univ, true_and, Hits, forall_mem_insert, G, ne_eq, ← Nat.pos_iff_ne_zero, card_pos]
    by_cases h : M.valid x
    · have hq := F.criterion x h
      tauto
    · tauto
  refine ⟨?_,?_,?_⟩
  · unfold Tally
    rw [sub]
    exact (card_filter_add_card_filter_not (s := fiber M d S) (p := fun x => G x = 0)).symm
  · filter_upwards [eventually_ge_atTop (Fintype.card I)] with N hN
    let B := fiber M d (insert a S)
    have hB (x) (hx : x ∈ B) : G x - 1 ∈ range N := by
      change x ∈ fiber M d (insert a S) at hx
      rw [sub] at hx
      have hh := (mem_filter.mp hx).2
      have hl : G x ≤ N := (card_le_univ _).trans hN
      exact mem_range.mpr (by omega)
    refine (card_eq_sum_card_fiberwise hB).trans ?_
    apply sum_congr rfl
    intro r _
    apply congrArg Finset.card
    ext x
    simp only [B, sub, mem_filter, layer]
    change (x ∈ fiber M d S ∧ G x ≠ 0) ∧ G x - 1 = r ↔ x ∈ fiber M d S ∧ G x = r + 1
    rw [and_assoc]
    exact and_congr_right fun _ => by omega
  · intro r
    unfold Return
    have pos (x) (hx : x ∈ layer F d (r+1)) : 0 < d b := by
      obtain ⟨⟨hv,he,_⟩,hr⟩ := (mem_layer ..).mp hx
      obtain ⟨i,hi⟩ := card_pos.mp (show 0 < (F.win x b).card by omega)
      have hs := (F.move x hv b a (Or.inr ⟨rfl,rfl⟩) i hi).2.1
      have := congrArg (fun w : W n => w b) hs
      simp [he,hab] at this
      omega
    split_ifs with hp
    · let d' := shift a b d
      have hs := shift_spec a b d hp
      let U := (layer F d (r+1)).sigma fun x => F.win x b
      let L := (layer F d' r).sigma fun x => F.win x a
      have hc : U.card = L.card := by
        refine card_bij' (fun z _ => ⟨F.turn z.1 z.2,z.2⟩) (fun z _ => ⟨F.turn z.1 z.2,z.2⟩) ?_ ?_ ?_ ?_
        · rintro ⟨x,i⟩ hz
          obtain ⟨hx,hi⟩ := mem_sigma.mp hz
          obtain ⟨⟨hv,he,hf⟩,hr⟩ := (mem_layer ..).mp hx
          obtain ⟨vy,eq,hu,hw,_,_,hb⟩ := F.move x hv b a (Or.inr ⟨rfl,rfl⟩) i hi
          refine mem_sigma.mpr ⟨(mem_layer ..).mpr ⟨⟨vy,?_,hb.mp hf⟩,?_⟩,?_⟩
          · rw [he,hs] at eq
            exact (add_right_cancel eq).symm
          · rw [hu,card_erase_of_mem hi,hr,Nat.add_sub_cancel]
          · rw [hw]
            exact mem_insert_self ..
        · rintro ⟨x,i⟩ hz
          obtain ⟨hx,hi⟩ := mem_sigma.mp hz
          obtain ⟨⟨hv,he,hf⟩,hr⟩ := (mem_layer ..).mp hx
          obtain ⟨vy,eq,hu,hw,hn,_,hb⟩ := F.move x hv a b (Or.inl ⟨rfl,rfl⟩) i hi
          refine mem_sigma.mpr ⟨(mem_layer ..).mpr ⟨⟨vy,?_,hb.mp hf⟩,?_⟩,?_⟩
          · rw [he,show d' + Finsupp.single b 1 = _ from hs.symm] at eq
            exact (add_right_cancel eq).symm
          · rw [hw,card_insert_of_notMem hn,hr]
          · rw [hw]
            exact mem_insert_self ..
        · rintro ⟨x,i⟩ hz
          obtain ⟨hx,hi⟩ := mem_sigma.mp hz
          exact congrArg (fun y => Sigma.mk y i) (F.move x ((mem_layer ..).mp hx).1.1 b a
            (Or.inr ⟨rfl,rfl⟩) i hi).2.2.2.2.2.1
        · rintro ⟨x,i⟩ hz
          obtain ⟨hx,hi⟩ := mem_sigma.mp hz
          exact congrArg (fun y => Sigma.mk y i) (F.move x ((mem_layer ..).mp hx).1.1 a b
            (Or.inl ⟨rfl,rfl⟩) i hi).2.2.2.2.2.1
      simp only [U,L,card_sigma] at hc
      simpa only [sum_const,nsmul_eq_mul,Nat.cast_id,d'] using
        (sum_congr rfl (s₁ := layer F d (r+1))
          (g := fun _ => r+1) (f := fun x => (F.win x b).card)
          (fun x hx => ((mem_layer ..).mp hx).2)).symm.trans
          (hc.trans (sum_congr rfl (g := fun _ => r + d' a - d' b) fun x hx => by
            obtain ⟨⟨hv,he,_⟩,hr⟩ := (mem_layer ..).mp hx
            have := F.balance x hv
            rw [he,hr] at this
            omega))
    · have h : layer F d (r+1) = ∅ := eq_empty_iff_forall_notMem.mpr fun x hx => hp (pos x hx)
      simp [h]
end Flip2509
end

open scoped Classical
open Finset Filter
noncomputable section
namespace Flip2509
variable {n : ℕ} {a b : Fin n} {S : Gap n}

lemma weighted {J : Type} [Fintype J] {T : J → W n → Gap n → ℕ} {f : J → W n → ℕ → ℕ}
    (p : J → ℕ) (h : ∀ j, Layers (T j) a b S (f j)) :
    Layers (fun d s => ∑ j, T j d s * p j) a b S (fun d r => ∑ j, f j d r * p j) := by
  intro d
  refine ⟨?_,?_,?_⟩
  · rw [← sum_add_distrib]
    apply sum_congr rfl
    intro j _
    rw [(h j d).1, add_mul]
  · have hh := eventually_all.mpr fun j => (h j d).2.1
    filter_upwards [hh] with N hN
    rw [sum_comm]
    apply sum_congr rfl
    intro j _
    rw [hN j, sum_mul]
  · intro r
    simp only [sum_mul]
    by_cases hd : 0 < d b
    · simp only [Return, if_pos hd,sum_mul]
      apply sum_congr rfl
      intro j _
      have h' := (h j d).2.2 r
      simp only [Return,if_pos hd] at h'
      rw [mul_right_comm,h',mul_right_comm]
    · simp only [Return, if_neg hd]
      apply sum_eq_zero
      intro j _
      have h' := (h j d).2.2 r
      simp only [Return,if_neg hd] at h'
      rw [mul_right_comm,h',zero_mul]

lemma lower {T U : W n → Gap n → ℕ} {f g : W n → ℕ → ℕ}
    (hab : b.val = a.val + 1) (hT : Layers T a b S f) (hU : Layers U a b S g)
    (w : ℕ) (h : ∀ d, Finsupp.weight Fin.val d < w → T d S = U d S)
    (d : W n) (hd : Finsupp.weight Fin.val d ≤ w) :
    T d (insert a S) = U d (insert a S) := by
  let wt : W n →+ ℕ := Finsupp.weight Fin.val
  have claim (k : ℕ) (hk : k ≤ w) (x : W n) (hx : wt x = k) :
      T x (insert a S) = U x (insert a S) ∧ (k < w → ∀ r, f x r = g x r) := by
    induction k using Nat.strong_induction_on generalizing x with
    | h k ih =>
      have hp (r : ℕ) : f x (r+1) = g x (r+1) := by
        apply Nat.eq_of_mul_eq_mul_right (Nat.succ_pos r)
        rw [(hT x).2.2,(hU x).2.2]
        unfold Return
        split_ifs with hpos
        · have hs : wt (shift a b x) < k := by
            have hh := congrArg wt (shift_spec a b x hpos)
            simp only [map_add,wt,Finsupp.weight_single,one_smul] at hh
            dsimp [wt] at hx ⊢
            omega
          rw [(ih _ hs (by omega) _ rfl).2 (by omega) r]
        · rfl
      obtain ⟨N,hn,hm⟩ := ((hT x).2.1.and (hU x).2.1).exists
      have hh := hn.trans ((sum_congr rfl fun r _ => hp r).trans hm.symm)
      refine ⟨hh,fun hk' r => ?_⟩
      cases r with
      | zero =>
        have he := h x (hx.trans_lt hk')
        rw [(hT x).1,(hU x).1,hh] at he
        exact add_right_cancel he
      | succ r => exact hp r
  exact (claim _ hd _ rfl).1
end Flip2509
end

open scoped Classical
open Finset
noncomputable section
namespace Flip2509
variable {X : Type} [Fintype X] {n : ℕ}

lemma tally_empty (M : Model X n) (d : W n) (p : X → Prop)
    (h : ∀ x, p x ↔ M.valid x ∧ M.content x = d) :
    Tally M d ∅ = Nat.card {x // p x} := by
  rw [Nat.card_congr (Equiv.subtypeEquivRight h),Nat.card_eq_fintype_card,
    Fintype.card_subtype]
  unfold Tally fiber
  apply congrArg Finset.card
  ext x
  rw [mem_filter,mem_filter]
  simp [Hits]

lemma tally_as_card (M : Model X n) (d : W n) (S : Gap n) (p : X → Prop)
    (h : ∀ x, p x ↔ M.valid x ∧ M.content x = d) :
    Tally M d S = Nat.card {x : Subtype p // ∀ j ∈ S, M.bad x.val j} := by
  change Tally M d S = Nat.card {x : Subtype p // Hits M x.val S}
  rw [Nat.card_congr (Equiv.subtypeSubtypeEquivSubtypeInter p (fun x => Hits M x S)),
    Nat.card_eq_fintype_card,Fintype.card_subtype]
  unfold Tally fiber
  apply congrArg Finset.card
  ext x
  rw [mem_filter,mem_filter]
  simp [h,and_assoc]

lemma tally_last (M : Model X n) (a : Fin n) (h : ∀ x, ¬ M.bad x a)
    (d : W n) (S : Gap n) : Tally M d (insert a S) = 0 := by
  apply card_eq_zero.mpr
  apply eq_empty_iff_forall_notMem.mpr
  intro x hx
  exact h x ((mem_filter.mp hx).2.2.2 a (mem_insert_self ..))

end Flip2509
end

open scoped Classical
open Finset
noncomputable section
namespace Flip2509
variable {n : ℕ}

abbrev Row (ν : n.Partition) := Fin (ν.parts.sort (· ≥ ·)).length
abbrev Rows (ν : n.Partition) := Row ν → Gap n

def rowModel (ν : n.Partition) : Model (Rows ν) n where
  valid f := ∀ i, (f i).card = (ν.parts.sort (· ≥ ·)).get i
  content f := ∑ i, ∑ j ∈ f i, Finsupp.single j 1
  bad f a := ∃ i, ∃ b ∈ f i, b.val = a.val + 1 ∧ a ∉ f i

def rowSweep (ν : n.Partition) (a b : Fin n) (hab : b.val = a.val + 1)
    (S : Gap n) (hs : ∀ j ∈ S, a.val + 1 < j.val ∨ j.val + 1 < a.val) :
    Sweep (rowModel ν) a b S (Row ν) := by
  classical
  let win := fun (x : Rows ν) (u : Fin n) =>
    univ.filter fun i => u ∈ x i ∧ (a ∉ x i ∨ b ∉ x i)
  let turn := fun (x : Rows ν) (i j : Row ν) =>
    if j = i then (x j).map (Equiv.swap a b).toEmbedding else x j
  have count (x : Rows ν) (u : Fin n) :
      (rowModel ν).content x u = ∑ i, if u ∈ x i then 1 else 0 := by
    simp only [rowModel, Finsupp.finsetSum_apply, Finsupp.single_apply]
    apply sum_congr rfl
    intro i _
    simp [eq_comm]
  have hw (x : Rows ν) (i : Row ν) (u : Fin n) :
      i ∈ win x u ↔ u ∈ x i ∧ (a ∉ x i ∨ b ∉ x i) := by simp [win]
  refine ⟨win,turn,?_,?_,?_⟩
  · intro x _
    constructor
    · rintro ⟨i,c,hc,hca,ha⟩
      have : c = b := Fin.ext (hca.trans hab.symm)
      subst c
      exact ⟨i, (hw _ _ _).mpr ⟨hc,Or.inl ha⟩⟩
    · rintro ⟨i,hi⟩
      obtain ⟨hb,h⟩ := (hw _ _ _).mp hi
      exact ⟨i,b,hb,hab,h.resolve_right (not_not.mpr hb)⟩
  · intro x _
    rw [count, count]
    simp only [win, card_filter, ← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    by_cases ha : a ∈ x i <;> by_cases hb : b ∈ x i <;> simp [ha,hb]
  · intro x hx u v huv i hi
    let y := turn x i
    have ne : u ≠ v := by
      rcases huv with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> omega
    obtain ⟨hu,h⟩ := (hw _ _ _).mp hi
    have hv : v ∉ x i := by
      rcases huv with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> tauto
    have eq : Equiv.swap a b = Equiv.swap u v := by
      rcases huv with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · rfl
      · exact Equiv.swap_comm _ _
    have off {j : Row ν} (hj : j ≠ i) : y j = x j := if_neg hj
    have on : y i = insert v ((x i).erase u) := by
      ext z
      simp only [y, turn, if_pos, eq, mem_map_equiv, Equiv.symm_swap, mem_insert, mem_erase]
      by_cases zu : z = u
      · subst z
        simp [ne,hv]
      by_cases zv : z = v
      · subst z
        simp [hu]
      simp [Equiv.swap_apply_of_ne_of_ne zu zv,zu,zv]
    have yu : u ∉ y i := by simp [on,ne]
    have yv : v ∈ y i := by simp [on]
    have miss : a ∉ y i ∨ b ∉ y i := by
      rcases huv with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> tauto
    refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
    · intro j
      change (y j).card = _
      by_cases hj : j = i
      · simp [y,turn,hj,hx i]
      · rw [off hj]
        exact hx j
    · let g := fun f : Gap n => ∑ j ∈ f, Finsupp.single j (1 : ℕ)
      have rest : (∑ j ∈ univ.erase i, g (y j)) = ∑ j ∈ univ.erase i, g (x j) :=
        sum_congr rfl fun j hj => congrArg g (off (mem_erase.mp hj).1)
      have gx : g (x i) = g ((x i).erase u) + Finsupp.single u 1 :=
        (sum_erase_add _ _ hu).symm
      have gy : g (y i) = Finsupp.single v 1 + g ((x i).erase u) := by
        rw [on]
        exact sum_insert (by simp [hv])
      change (∑ j, g (x j)) + _ = (∑ j, g (y j)) + _
      rw [← sum_erase_add univ (fun j => g (x j)) (mem_univ i),
          ← sum_erase_add univ (fun j => g (y j)) (mem_univ i), rest, gx, gy]
      ac_rfl
    · change win y u = _
      ext j
      by_cases hj : j = i
      · simp [hj,hw,yu]
      · simp [hw,off hj,hj]
    · change win y v = _
      ext j
      by_cases hj : j = i
      · simp [hj,hw,yv,miss]
      · simp [hw,off hj,hj]
    · exact fun h => hv ((hw _ _ _).mp h).1
    · change turn y i = x
      funext j
      by_cases hj : j = i
      · subst j
        ext z
        simp only [y,turn,if_pos,mem_map_equiv,Equiv.symm_swap,Equiv.swap_apply_self]
      · exact (if_neg hj).trans (off hj)
    · have stay (j : Row ν) (c : Fin n) (ha : c ≠ a) (hb : c ≠ b) :
          c ∈ y j ↔ c ∈ x j := by
        by_cases hj : j = i
        · simp only [y,turn,if_pos hj,mem_map_equiv,Equiv.symm_swap,
            Equiv.swap_apply_of_ne_of_ne ha hb]
        · rw [off hj]
      change (∀ z ∈ S, ∃ j, ∃ c ∈ x j, c.val = z.val + 1 ∧ z ∉ x j) ↔
        (∀ z ∈ S, ∃ j, ∃ c ∈ y j, c.val = z.val + 1 ∧ z ∉ y j)
      refine forall_congr' fun z => forall_congr' fun hz => ?_
      have gap := hs z hz
      have hz' (j : Row ν) := stay j z (by omega) (by omega)
      refine exists_congr fun j => exists_congr fun c => ?_
      by_cases hc : c.val = z.val + 1
      · have hc' := stay j c (by omega) (by omega)
        simp only [hc', hz']
      · simp [hc]

end Flip2509
end

open scoped Classical
open Finset OMA.S_arxiv_2509_02841_c2 OMA.R_arxiv_2509_02841_c2_R1
noncomputable section
namespace Flip2509
variable {n : ℕ} {V : Type} [PartialOrder V]

def col (C : Finset V) (c : V → Fin n) (u : Fin n) := C.filter fun x => c x = u
def edge (e : V ≃ Fin n) (x y : V) := e x < e y ∧ Incomparable x y
def arrows (e : V ≃ Fin n) (C : Finset V) (c : V → Fin n) (u v : Fin n) :=
  ((col C c u) ×ˢ (col C c v)).filter fun z => edge e z.1 z.2
def Path (e : V ≃ Fin n) (C : Finset V) : Prop :=
  ∀ x ∈ C, ∀ y ∈ C, e x < e y →
    (∃ z ∈ C, edge e x z) ∧ (∃ z ∈ C, edge e z y)

end Flip2509
end

open scoped Classical
open Finset OMA.S_arxiv_2509_02841_c2 OMA.R_arxiv_2509_02841_c2_R1
noncomputable section
namespace Flip2509
variable {n : ℕ} {V : Type} [PartialOrder V]

lemma piece (e : V ≃ Fin n) (he : IsNaturalUnitIntervalOrder e)
    (C : Finset V) (hC : Path e C)
    (c : V → Fin n) (hc : ∀ x y, Incomparable x y → c x ≠ c y)
    (u v : Fin n) (hne : u ≠ v) (hu : ∀ x ∈ C, c x = u ∨ c x = v) :
    (col C c u).card ≤ (col C c v).card + 1 ∧
    ((col C c u).card ≤ (col C c v).card → ∃ f : V → V,
      Set.InjOn f ↑(col C c u) ∧ ∀ x ∈ col C c u, f x ∈ col C c v ∧ Incomparable x (f x)) ∧
    ((col C c u).card > (col C c v).card →
      (arrows e C c u v).card = (arrows e C c v u).card) := by
  classical
  let K := col C c
  let E := arrows e C c
  let Src := fun r s => (E r s).image Prod.fst
  let Dst := fun r s => (E r s).image Prod.snd
  have info {r s : Fin n} {x y : V} :
      (x,y) ∈ E r s ↔ x ∈ K r ∧ y ∈ K s ∧ edge e x y := by
    simp [E, K, arrows, and_assoc]
  have color {x : V} {r : Fin n} (hx : x ∈ K r) : c x = r := (mem_filter.mp hx).2
  have cell {x : V} {r : Fin n} (hx : x ∈ K r) : x ∈ C := (mem_filter.mp hx).1
  have left {x y z : V} (hx : edge e x z) (hy : edge e y z) (eq : c x = c y) : x = y := by
    rcases lt_trichotomy (e x) (e y) with l|m|g
    · exact (hc x y (between_edges e he l hy.1 hx.2).1 eq).elim
    · exact e.injective m
    · exact (hc y x (between_edges e he g hx.1 hy.2).1 eq.symm).elim
  have right {x y z : V} (hx : edge e z x) (hy : edge e z y) (eq : c x = c y) : x = y := by
    rcases lt_trichotomy (e x) (e y) with l|m|g
    · exact (hc x y (between_edges e he hx.1 l hy.2).2 eq).elim
    · exact e.injective m
    · exact (hc y x (between_edges e he hy.1 g hx.2).2 eq.symm).elim
  have src (r s : Fin n) : Src r s ⊆ K r ∧ (Src r s).card = (E r s).card := by
    constructor
    · intro x hx
      obtain ⟨⟨a,b⟩,h,rfl⟩ := mem_image.mp hx
      exact (info.mp h).1
    · apply card_image_iff.mpr
      rintro ⟨a,b⟩ h ⟨x,y⟩ h' (eq : a = x)
      subst x
      obtain ⟨_,hb,h1⟩ := info.mp h
      obtain ⟨_,hy,h2⟩ := info.mp h'
      exact Prod.ext rfl (right h1 h2 ((color hb).trans (color hy).symm))
  have dst (r s : Fin n) : Dst r s ⊆ K s ∧ (Dst r s).card = (E r s).card := by
    constructor
    · intro y hy
      obtain ⟨⟨a,b⟩,h,rfl⟩ := mem_image.mp hy
      exact (info.mp h).2.1
    · apply card_image_iff.mpr
      rintro ⟨a,b⟩ h ⟨x,y⟩ h' (eq : b = y)
      subst y
      obtain ⟨ha,_,h1⟩ := info.mp h
      obtain ⟨hx,_,h2⟩ := info.mp h'
      exact Prod.ext (left h1 h2 ((color ha).trans (color hx).symm)) rfl
  have outgoing {r s : Fin n} (cover : ∀ x ∈ C, c x = r ∨ c x = s)
      {x y : V} (hx : x ∈ K r) (hy : y ∈ C) (lt : e x < e y) : x ∈ Src r s := by
    obtain ⟨z,hz,hz'⟩ := (hC x (cell hx) y hy lt).1
    have cs := (cover _ hz).resolve_left fun h => hc x z hz'.2 ((color hx).trans h.symm)
    exact mem_image.mpr ⟨(x,z),info.mpr ⟨hx,mem_filter.mpr ⟨hz,cs⟩,hz'⟩,rfl⟩
  have incoming {x y : V} (hx : x ∈ C) (hy : y ∈ K u) (lt : e x < e y) : y ∈ Dst v u := by
    obtain ⟨z,hz,hz'⟩ := (hC x hx y (cell hy) lt).2
    have cs := (hu _ hz).resolve_left fun h => hc z y hz'.2 (h.trans (color hy).symm)
    exact mem_image.mpr ⟨(z,y),info.mpr ⟨mem_filter.mpr ⟨hz,cs⟩,hy,hz'⟩,rfl⟩
  have top {x y : V} (hx : x ∈ K u) (h : x ∉ Src u v) (hy : y ∈ C) : e y ≤ e x :=
    le_of_not_gt fun l => h (outgoing hu hx hy l)
  have missOut : (K u \ Src u v).card ≤ 1 := by
    apply card_le_one.mpr
    intro x hx y hy
    obtain ⟨hx,h⟩ := mem_sdiff.mp hx
    obtain ⟨hy,h'⟩ := mem_sdiff.mp hy
    exact e.injective (le_antisymm (top hy h' (cell hx)) (top hx h (cell hy)))
  have missIn : (K u \ Dst v u).card ≤ 1 := by
    apply card_le_one.mpr
    intro x hx y hy
    obtain ⟨hx,h⟩ := mem_sdiff.mp hx
    obtain ⟨hy,h'⟩ := mem_sdiff.mp hy
    exact e.injective (le_antisymm
      (le_of_not_gt fun l => h (incoming (cell hy) hx l))
      (le_of_not_gt fun l => h' (incoming (cell hx) hy l)))
  have out := card_sdiff_add_card_eq_card (src u v).1
  have inn := card_sdiff_add_card_eq_card (dst v u).1
  rw [(src u v).2] at out
  rw [(dst v u).2] at inn
  have bound1 := card_le_card (dst u v).1
  have bound2 := card_le_card (src v u).1
  rw [(dst u v).2] at bound1
  rw [(src v u).2] at bound2
  change (K u).card ≤ (K v).card + 1 ∧ _ ∧ ((K u).card > (K v).card → (E u v).card = (E v u).card)
  refine ⟨by omega,?_,by omega⟩
  intro small
  change (K u).card ≤ (K v).card at small
  have pick (R : V → V → Prop)
      (existsR : ∀ x ∈ K u, ∃ y ∈ K v, R x y)
      (unique : ∀ x ∈ K u, ∀ z ∈ K u, ∀ y, R x y → R z y → x = z)
      (good : ∀ x y, R x y → Incomparable x y) :
      ∃ f : V → V, Set.InjOn f ↑(K u) ∧ ∀ x ∈ K u, f x ∈ K v ∧ Incomparable x (f x) := by
    let f := fun x => if h : x ∈ K u then (existsR x h).choose else x
    have spec (x) (hx : x ∈ K u) : f x ∈ K v ∧ R x (f x) := by
      simpa only [f,dif_pos hx] using (existsR x hx).choose_spec
    refine ⟨f,?_,fun x hx => ⟨(spec _ hx).1,good _ _ (spec _ hx).2⟩⟩
    intro x hx z hz eq
    exact unique x hx z hz (f z) (eq ▸ (spec x hx).2) (spec z hz).2
  by_cases all : K u ⊆ Src u v
  · apply pick (edge e) _ (fun x hx z hz _ h g => left h g ((color hx).trans (color hz).symm))
      (fun _ _ h => h.2)
    intro x hx
    obtain ⟨⟨w,y⟩,h,rfl⟩ := mem_image.mp (all hx)
    exact ⟨y,(info.mp h).2⟩
  · obtain ⟨x,hx,h⟩ := not_subset.mp all
    have reverse : K v ⊆ Src v u := by
      intro y hy
      have ne : e y ≠ e x := by
        intro eq
        have hxy := e.injective eq
        exact hne ((color hx).symm.trans ((congrArg c hxy.symm).trans (color hy)))
      exact outgoing (fun z hz => (hu z hz).symm) hy (cell hx)
        (lt_of_le_of_ne (top hx h (cell hy)) ne)
    have back : Dst v u = K u := by
      refine eq_of_subset_of_card_le (dst v u).1 ?_
      rw [(dst v u).2, ← (src v u).2]
      exact small.trans (card_le_card reverse)
    apply pick (fun x y => edge e y x) _
      (fun x hx z hz _ h g => right h g ((color hx).trans (color hz).symm))
      (fun _ _ h => ⟨h.2.2,h.2.1⟩)
    intro z hz
    obtain ⟨⟨y,w⟩,g,rfl⟩ := mem_image.mp (show z ∈ Dst v u by rwa [back])
    exact ⟨y,(info.mp g).1,(info.mp g).2.2⟩
end Flip2509
end

open scoped Classical
open Finset OMA.S_arxiv_2509_02841_c2 OMA.R_arxiv_2509_02841_c2_R1
noncomputable section
namespace Flip2509
variable {n : ℕ} {V : Type} [PartialOrder V]

def reaches (A : Finset V) (x y : V) : Prop :=
  ∀ P : V → Prop, (∀ u ∈ A, ∀ v ∈ A, Incomparable u v → P u → P v) → P x → P y

def chain (A : Finset V) (x : V) := A.filter (reaches A x)
def chains (A : Finset V) := A.image (chain A)
def joins (A : Finset V) (C : Finset V) :=
  ∀ x ∈ C, ∀ y ∈ A, Incomparable x y → y ∈ C

variable {A C D : Finset V} {x y : V}

lemma inc_sym {x y : V} (h : Incomparable x y) : Incomparable y x := ⟨h.2,h.1⟩
lemma self_mem (hx : x ∈ A) : x ∈ chain A x := mem_filter.mpr ⟨hx,fun _ _ h => h⟩
lemma reaches.symm (h : reaches A x y) : reaches A y x := by
  intro P hp hy
  by_contra hn
  exact h (fun u => ¬ P u) (fun u hu v hv e hu' hv' =>
    hu' (hp v hv u hu (inc_sym e) hv')) hn hy

lemma chain_eq (_hx : x ∈ A) (hy : y ∈ chain A x) : chain A y = chain A x := by
  have hr := (mem_filter.mp hy).2
  ext z
  simp only [chain,mem_filter]
  exact and_congr_right fun _ => ⟨fun h P hp ex => h P hp (hr P hp ex),
    fun h P hp ey => h P hp (hr.symm P hp ey)⟩

lemma chain_part (hc : C ∈ chains A) (hx : x ∈ C) : x ∈ A ∧ chain A x = C := by
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hc
  exact ⟨(mem_filter.mp hx).1,chain_eq hu hx⟩

lemma chain_joins (hc : C ∈ chains A) : joins A C := by
  intro x hx y hy e
  obtain ⟨ha,rfl⟩ := chain_part hc hx
  exact mem_filter.mpr ⟨hy,fun P hp ex => hp _ ha _ hy e ex⟩

lemma chains_disjoint (hc : C ∈ chains A) (hd : D ∈ chains A) (hne : C ≠ D) :
    Disjoint C D := by
  exact disjoint_left.mpr fun _ hx hy =>
    hne ((chain_part hc hx).2.symm.trans (chain_part hd hy).2)

lemma chain_path (e : V ≃ Fin n) (he : IsNaturalUnitIntervalOrder e)
    (hc : C ∈ chains A) : Path e C := by
  intro x hx y hy hlt
  obtain ⟨hu,hx'⟩ := chain_part hc hx
  obtain ⟨hv,hy'⟩ := chain_part hc hy
  constructor
  · by_contra hn
    have hr : reaches A x y := (mem_filter.mp (hx'.symm ▸ hy : y ∈ chain A x)).2
    refine not_le_of_gt hlt (hr (fun z => z ∈ C ∧ e z ≤ e x) ?_ ⟨hx,le_rfl⟩).2
    rintro u _ v hv' h ⟨hc',hle⟩
    have hh := chain_joins hc _ hc' _ hv' h
    refine ⟨hh,le_of_not_gt fun hgt => hn ⟨v,hh,hgt,?_⟩⟩
    rcases hle.eq_or_lt with heq|hl
    · exact e.injective heq ▸ h
    · exact (between_edges e he hl hgt h).2
  · by_contra hn
    have hr : reaches A y x := (mem_filter.mp (hy'.symm ▸ hx : x ∈ chain A y)).2
    refine not_le_of_gt hlt (hr (fun z => z ∈ C ∧ e y ≤ e z) ?_ ⟨hy,le_rfl⟩).2
    rintro u _ v hv' h ⟨hc',hle⟩
    have hh := chain_joins hc _ hc' _ hv' h
    refine ⟨hh,le_of_not_gt fun hgt => hn ⟨v,hh,hgt,?_⟩⟩
    rcases hle.eq_or_lt with heq|hl
    · exact (e.injective heq).symm ▸ inc_sym h
    · exact (between_edges e he hgt hl (inc_sym h)).1

lemma chain_sum {B : Type} [AddCommMonoid B] (A : Finset V) (f : V → B) :
    ∑ C ∈ chains A, ∑ x ∈ C, f x = ∑ x ∈ A, f x := by
  have hw : (chains A).biUnion id = A := by
    ext x
    exact mem_biUnion.trans ⟨fun ⟨_,hc,hx⟩ => (chain_part hc hx).1,
      fun hx => ⟨_,mem_image_of_mem _ hx,self_mem hx⟩⟩
  have h := sum_biUnion (s := chains A) (f := f) (t := id)
    (fun _ hc _ hd hn => chains_disjoint hc hd hn)
  rw [hw] at h
  exact h.symm
end Flip2509
end

open scoped Classical
open Finset OMA.S_arxiv_2509_02841_c2 OMA.R_arxiv_2509_02841_c2_R1
noncomputable section
namespace Flip2509
variable {n : ℕ} {V : Type} [PartialOrder V]

def Matches (c : V → Fin n) (j : Fin n) : Prop :=
  ∃ f : {x // (c x).val = j.val + 1} ↪ {x // (c x).val = j.val},
    ∀ x, Incomparable x.val (f x).val

def Proper (c : V → Fin n) := ∀ x y, Incomparable x y → c x ≠ c y

def shade (C : Finset V) (a b : Fin n) (c : V → Fin n) :=
  fun x => if x ∈ C then Equiv.swap a b (c x) else c x

variable [Fintype V]

def paint (e : V ≃ Fin n) (k : ℕ) : Model (V → Fin n) n where
  valid c := Proper c ∧ coloringInv e c = k
  content c := ∑ x, Finsupp.single (c x) 1
  bad c j := ¬ Matches c j

def palette (a b : Fin n) (c : V → Fin n) := univ.filter fun x => c x = a ∨ c x = b

def gain (a b : Fin n) (c : V → Fin n) (u : Fin n) :=
  (chains (palette a b c)).filter fun C => (col C c (Equiv.swap a b u)).card < (col C c u).card

variable {e : V ≃ Fin n} {a b u v : Fin n} {C D : Finset V} {c : V → Fin n}

lemma in_chain (hc : C ∈ chains (palette a b c)) :
    ∀ x ∈ C, c x = a ∨ c x = b :=
  fun _ hx => (mem_filter.mp (chain_part hc hx).1).2

lemma swap_pair (h : u = a ∧ v = b ∨ u = b ∧ v = a) :
    Equiv.swap a b u = v ∧ Equiv.swap a b v = u := by
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp

lemma switch_col {V : Type} (C : Finset V) (c : V → Fin n) (h : u = a ∧ v = b ∨ u = b ∧ v = a) :
    col C (shade C a b c) u = col C c v := by
  ext x
  simp only [col,mem_filter]
  exact and_congr_right fun hx => by
    rw [shade, if_pos hx]
    exact (Equiv.swap a b).injective.eq_iff' (swap_pair h).2

lemma switch_mem (hc : C ∈ chains (palette a b c)) :
    palette a b (shade C a b c) = palette a b c := by
  ext x
  unfold palette
  rw [mem_filter,mem_filter]
  by_cases hx : x ∈ C
  · rcases in_chain hc x hx with h|h <;> simp [shade,hx,h]
  · simp [shade,hx]

lemma others_col (hc : C ∈ chains (palette a b c)) (hd : D ∈ chains (palette a b c))
    (hne : D ≠ C) (t : Fin n) : col D (shade C a b c) t = col D c t := by
  ext x
  simp only [col,mem_filter]
  exact and_congr_right fun hx => by
    simp [shade,disjoint_left.mp (chains_disjoint hd hc hne) hx]

lemma switch_gain (h : u = a ∧ v = b ∨ u = b ∧ v = a) (hc : C ∈ gain a b c u) :
    gain a b (shade C a b c) u = (gain a b c u).erase C ∧
    gain a b (shade C a b c) v = insert C (gain a b c v) ∧ C ∉ gain a b c v := by
  have hh : v = a ∧ u = b ∨ v = b ∧ u = a := by tauto
  have ⟨he,hf⟩ := swap_pair h
  have ⟨hm,hk⟩ := mem_filter.mp hc
  rw [he] at hk
  have hy : C ∈ gain a b (shade C a b c) v :=
    mem_filter.mpr ⟨by rw [switch_mem hm];exact hm,by rw [hf,switch_col _ _ h,switch_col _ _ hh];exact hk⟩
  have hn : C ∉ gain a b (shade C a b c) u := by
    intro hy
    have := (mem_filter.mp hy).2
    rw [he,switch_col _ _ h,switch_col _ _ hh] at this
    exact (not_lt_of_ge hk.le) this
  have hn' : C ∉ gain a b c v := by
    intro hx
    have := (mem_filter.mp hx).2
    rw [hf] at this
    exact (not_lt_of_ge hk.le) this
  have eq (D) (t : Fin n) (hne : D ≠ C) :
      D ∈ gain a b (shade C a b c) t ↔ D ∈ gain a b c t := by
    simp only [gain,switch_mem hm,mem_filter]
    refine and_congr_right fun hd => ?_
    rw [others_col hm hd hne,others_col hm hd hne]
  refine ⟨?_,?_,hn'⟩
  · ext D
    by_cases h : D = C
    · simp [h,hn]
    · simp [eq D u h,h]
  · ext D
    by_cases h : D = C
    · simp [h,hy]
    · simp [eq D v h,h]

lemma cross (hc : C ∈ chains (palette a b c)) (hab : b.val = a.val + 1)
    {x y : V} (hx : x ∈ C) (hy : y ∉ C) (h : Incomparable x y) :
    shade C a b c x ≠ shade C a b c y ∧
    (shade C a b c x < shade C a b c y ↔ c x < c y) ∧
    (shade C a b c y < shade C a b c x ↔ c y < c x) := by
  have hn : y ∉ palette a b c := fun ha => hy (chain_joins hc _ hx _ ha h)
  simp only [palette,mem_filter,mem_univ,true_and,not_or] at hn
  rcases in_chain hc x hx with h|h <;>
    simp only [shade, if_pos hx, if_neg hy,h,Equiv.swap_apply_left,Equiv.swap_apply_right] <;> omega

lemma switch_proper (hc : C ∈ chains (palette a b c)) (hab : b.val = a.val + 1)
    (hp : Proper c) : Proper (shade C a b c) := by
  intro x y he
  by_cases hx : x ∈ C <;> by_cases hy : y ∈ C
  · simpa only [shade,if_pos hx,if_pos hy] using (Equiv.swap a b).injective.ne (hp _ _ he)
  · exact (cross hc hab hx hy he).1
  · exact (cross hc hab hy hx (inc_sym he)).1.symm
  · simpa only [shade,if_neg hx,if_neg hy] using hp _ _ he

lemma matched_congr {V : Type} [PartialOrder V] {c : V → Fin n} {d : V → Fin n} {j : Fin n}
    (h : ∀ x t, (t = j.val ∨ t = j.val + 1) → ((c x).val = t ↔ (d x).val = t)) :
    Matches c j ↔ Matches d j := by
  let f (t : ℕ) (ht : t = j.val ∨ t = j.val + 1) :=
    Equiv.subtypeEquivRight (fun x => h x t ht)
  let A := f j.val (Or.inl rfl)
  let B := f (j.val+1) (Or.inr rfl)
  constructor
  · rintro ⟨g,hg⟩
    exact ⟨B.symm.toEmbedding.trans (g.trans A.toEmbedding), fun x => hg (B.symm x)⟩
  · rintro ⟨g,hg⟩
    exact ⟨B.toEmbedding.trans (g.trans A.symm.toEmbedding), fun x => hg (B x)⟩

lemma switch_hits (k : ℕ) (hc : C ∈ chains (palette a b c)) (hab : b.val = a.val + 1)
    {S : Gap n} (hs : ∀ j ∈ S, a.val + 1 < j.val ∨ j.val + 1 < a.val) :
    Hits (paint e k) c S ↔ Hits (paint e k) (shade C a b c) S := by
  apply forall_congr' fun j => forall_congr' fun hj => not_congr ?_
  apply matched_congr
  intro x t ht
  by_cases hx : x ∈ C
  · have := hs j hj
    rcases in_chain hc x hx with h|h <;>
      simp only [shade,if_pos hx,h,Equiv.swap_apply_left,Equiv.swap_apply_right] <;> omega
  · simp [shade,hx]
end Flip2509
end

open scoped Classical
open Finset OMA.S_arxiv_2509_02841_c2 OMA.R_arxiv_2509_02841_c2_R1
noncomputable section
namespace Flip2509
variable {n : ℕ} {V : Type} [PartialOrder V] [Fintype V]
variable {e : V ≃ Fin n} {a b u v : Fin n} {C : Finset V} {c : V → Fin n}

lemma switch_inv (hc : C ∈ chains (palette a b c)) (hab : b.val = a.val + 1)
    (h : (arrows e C c b a).card = (arrows e C c a b).card) :
    coloringInv e (shade C a b c) = coloringInv e c := by
  classical
  let src (d : V → Fin n) := univ.filter fun p : V × V =>
    e p.1 < e p.2 ∧ Incomparable p.1 p.2 ∧ d p.2 < d p.1
  let inside := fun p : V × V => p.1 ∈ C ∧ p.2 ∈ C
  have count (d : V → Fin n) :
      coloringInv e d = ((src d).filter inside).card +
        ((src d).filter fun z => ¬inside z).card := by
    rw [coloringInv, Nat.card_eq_fintype_card, Fintype.card_subtype]
    exact (card_filter_add_card_filter_not (s := src d) inside).symm
  have both (d : V → Fin n) (hd : C ∈ chains (palette a b d)) :
      (src d).filter inside = arrows e C d b a := by
    have lt : a < b := by omega
    ext ⟨x,y⟩
    simp only [src,inside,arrows,col,mem_filter,mem_product,mem_univ,true_and]
    unfold edge
    by_cases hx : x ∈ C
    · by_cases hy : y ∈ C
      · rcases in_chain hd x hx with ha|ha <;> rcases in_chain hd y hy with hb|hb <;>
          simp [ha,hb,hx,hy,lt,lt.ne,lt.ne',not_lt_of_ge lt.le]
      · simp [hy]
    · simp [hx]
  have outside : ((src (shade C a b c)).filter fun z => ¬inside z) =
      ((src c).filter fun z => ¬inside z) := by
    ext ⟨x,y⟩
    simp only [src,inside,mem_filter,mem_univ,true_and]
    by_cases hu : Incomparable x y
    · by_cases hx : x ∈ C <;> by_cases hy : y ∈ C
      · simp [hx,hy]
      · rw [(cross hc hab hx hy hu).2.2]
      · rw [(cross hc hab hy hx (inc_sym hu)).2.1]
      · simp [shade,hx,hy]
    · simp [hu]
  have h' : C ∈ chains (palette a b (shade C a b c)) := by rwa [switch_mem hc]
  have flip : arrows e C (shade C a b c) b a = arrows e C c a b := by
    unfold arrows
    rw [switch_col _ _ (Or.inr ⟨rfl,rfl⟩),switch_col _ _ (Or.inl ⟨rfl,rfl⟩)]
  rw [count, count, outside, both _ hc, both _ h', flip, h]
end Flip2509
end

open scoped Classical
open Finset OMA.S_arxiv_2509_02841_c2 OMA.R_arxiv_2509_02841_c2_R1
noncomputable section
namespace Flip2509
variable {n : ℕ} {V : Type} [PartialOrder V] [Fintype V]
variable {e : V ≃ Fin n} {a b u v : Fin n} {C : Finset V} {c : V → Fin n}

lemma gain_criterion (he : IsNaturalUnitIntervalOrder e)
    (hab : b.val = a.val + 1) (hp : Proper c) :
    ¬ Matches c a ↔ (gain a b c b).Nonempty := by
  let A := palette a b c
  constructor
  · intro hn
    by_contra h
    have cand (C : Finset V) : ∃ f : V → V, C ∈ chains A →
        Set.InjOn f ↑(col C c b) ∧ ∀ x ∈ col C c b, f x ∈ col C c a ∧ Incomparable x (f x) := by
      by_cases hc : C ∈ chains A
      · have hk : (col C c b).card ≤ (col C c a).card := by
          refine le_of_not_gt fun hl => h ⟨C,mem_filter.mpr ⟨hc,?_⟩⟩
          rwa [Equiv.swap_apply_right]
        obtain ⟨f,hf⟩ := (piece e he C (chain_path e he hc) c hp b a (by omega)
          (fun x hx => (in_chain hc x hx).symm)).2.1 hk
        exact ⟨f,fun _ => hf⟩
      · exact ⟨id,fun hj => (hc hj).elim⟩
    choose f hf using cand
    let B := {x // (c x).val = a.val + 1}
    have hx (x : B) : c x.val = b := Fin.ext (x.property.trans hab.symm)
    have ha (x : B) : x.val ∈ A :=
      mem_filter.mpr ⟨mem_univ _,Or.inr (hx x)⟩
    let g (x : B) := f (chain A x.val) x.val
    have hg (x : B) : g x ∈ col (chain A x.val) c a ∧ Incomparable x.val (g x) :=
      (hf _ (mem_image_of_mem _ (ha x))).2 _ (mem_filter.mpr ⟨self_mem (ha x),hx x⟩)
    let w (x : B) : {x // (c x).val = a.val} :=
      ⟨g x,congrArg Fin.val (mem_filter.mp (hg x).1).2⟩
    apply hn
    refine ⟨⟨w,?_⟩,fun x => (hg x).2⟩
    intro x y heq
    have eq : g x = g y := congrArg Subtype.val heq
    have hs (x : B) : chain A (g x) = chain A x.val :=
      chain_eq (ha x) (mem_filter.mp (hg x).1).1
    have hi : chain A x.val = chain A y.val := by rw [← hs x,eq,hs y]
    apply Subtype.ext
    apply (hf _ (mem_image_of_mem _ (ha y))).1
    · exact mem_filter.mpr ⟨hi ▸ self_mem (ha x),hx x⟩
    · exact mem_filter.mpr ⟨self_mem (ha y),hx y⟩
    · simpa only [g,hi] using eq
  · rintro ⟨C,hC⟩ ⟨f,hf⟩
    obtain ⟨hc,hl⟩ := mem_filter.mp hC
    rw [Equiv.swap_apply_right] at hl
    let B := {x // (c x).val = a.val + 1}
    let g (x : V) (hx : x ∈ col C c b) : B :=
      ⟨x,(congrArg Fin.val (mem_filter.mp hx).2).trans hab⟩
    refine not_le_of_gt hl (card_le_card_of_injOn ?_ ?_ ?_)
    · exact fun x => if h : x ∈ col C c b then (f (g x h)).val else x
    · intro x hx
      simp only [mem_coe] at hx ⊢
      rw [dif_pos hx]
      have h := Fin.ext (f (g x hx)).property
      exact mem_filter.mpr ⟨chain_joins hc _ (mem_filter.mp hx).1 _
        (mem_filter.mpr ⟨mem_univ _,Or.inl h⟩) (hf (g x hx)),h⟩
    · intro x hx y hy hxy
      change x ∈ col C c b at hx
      change y ∈ col C c b at hy
      simp only [dif_pos hx,dif_pos hy] at hxy
      exact congrArg Subtype.val (f.injective (Subtype.ext hxy))
end Flip2509
end

open scoped Classical
open Finset OMA.S_arxiv_2509_02841_c2 OMA.R_arxiv_2509_02841_c2_R1
noncomputable section
namespace Flip2509
variable {n : ℕ} {V : Type} [PartialOrder V] [Fintype V]
variable {e : V ≃ Fin n} {a b u v : Fin n} {C : Finset V} {c : V → Fin n}

lemma count_all (e : V ≃ Fin n) (k : ℕ) (c : V → Fin n) (u : Fin n) :
    (paint e k).content c u = (col univ c u).card := by
  simp only [paint,Finsupp.finsetSum_apply,col,Finsupp.single_apply,card_filter]

lemma count_pair (e : V ≃ Fin n) (k : ℕ) (c : V → Fin n) (h : u = a ∨ u = b) :
    (paint e k).content c u = ∑ C ∈ chains (palette a b c), (col C c u).card := by
  rw [count_all]
  simp only [col,card_filter,chain_sum]
  symm
  apply sum_subset (subset_univ _)
  intro x _ hx
  have hn : c x ≠ u := fun he => hx (mem_filter.mpr ⟨mem_univ _,he.symm ▸ h⟩)
  simp [hn]

lemma gain_balance (he : IsNaturalUnitIntervalOrder e) (k : ℕ)
    (hab : b.val = a.val + 1) (hp : Proper c) :
    (gain a b c b).card + (paint e k).content c a =
      (gain a b c a).card + (paint e k).content c b := by
  rw [count_pair e k c (Or.inl rfl : a = a ∨ a = b),
    count_pair e k c (Or.inr rfl : b = a ∨ b = b)]
  simp only [gain,card_filter,Equiv.swap_apply_left,Equiv.swap_apply_right,← sum_add_distrib]
  apply sum_congr rfl
  intro C hc
  have hu := (piece e he C (chain_path e he hc) c hp a b (by omega) (in_chain hc)).1
  have hv := (piece e he C (chain_path e he hc) c hp b a (by omega)
    (fun x hx => (in_chain hc x hx).symm)).1
  split_ifs <;> omega
end Flip2509
end

open scoped Classical
open Finset OMA.S_arxiv_2509_02841_c2 OMA.R_arxiv_2509_02841_c2_R1
noncomputable section
namespace Flip2509
variable {n : ℕ} {V : Type} [PartialOrder V] [Fintype V]
variable {e : V ≃ Fin n} {a b u v : Fin n} {C : Finset V} {c : V → Fin n}

lemma split_count (e : V ≃ Fin n) (k : ℕ) (C : Finset V) (c : V → Fin n) (u : Fin n) :
    (paint e k).content c u = (col C c u).card + (col Cᶜ c u).card := by
  rw [count_all]
  simp only [col,card_filter]
  exact (sum_add_sum_compl C _).symm

lemma switch_content (he : IsNaturalUnitIntervalOrder e) (k : ℕ)
    (hab : b.val = a.val + 1) (hp : Proper c)
    (h : u = a ∧ v = b ∨ u = b ∧ v = a) (hc : C ∈ gain a b c u) :
    (paint e k).content c + Finsupp.single v 1 =
      (paint e k).content (shade C a b c) + Finsupp.single u 1 := by
  have hn : u ≠ v := by rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> omega
  have ⟨hm,hk⟩ := mem_filter.mp hc
  rw [(swap_pair h).1] at hk
  have hh : v = a ∧ u = b ∨ v = b ∧ u = a := by tauto
  have h' (x) (hx : x ∈ C) : c x = u ∨ c x = v := by
    have := in_chain hm x hx
    rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> tauto
  have hl := (piece e he C (chain_path e he hm) c hp u v hn h').1
  ext t
  have hout : col Cᶜ (shade C a b c) t = col Cᶜ c t := by
    ext x
    simp only [col,mem_filter,mem_compl]
    exact and_congr_right fun hx => by simp [shade,hx]
  rw [Finsupp.add_apply,Finsupp.add_apply,split_count e k C,split_count e k C,hout]
  by_cases hu : u = t
  · subst t
    rw [switch_col C c h,Finsupp.single_eq_same,Finsupp.single_eq_of_ne hn]
    omega
  by_cases hv : v = t
  · subst t
    rw [switch_col C c hh,Finsupp.single_eq_same,Finsupp.single_eq_of_ne hn.symm]
    omega
  have ht : col C (shade C a b c) t = col C c t := by
    ext x
    simp only [col,mem_filter]
    refine and_congr_right fun hx => ?_
    have ⟨huv,hvu⟩ := swap_pair h
    rcases h' x hx with hx'|hx' <;> simp [shade,hx,hx',huv,hvu,hu,hv]
  rw [ht,Finsupp.single_eq_of_ne (Ne.symm hu),Finsupp.single_eq_of_ne (Ne.symm hv)]
end Flip2509
end

open scoped Classical
open Finset OMA.S_arxiv_2509_02841_c2 OMA.R_arxiv_2509_02841_c2_R1
noncomputable section
namespace Flip2509
variable {n : ℕ} {V : Type} [PartialOrder V] [Fintype V]

def colourSweep (e : V ≃ Fin n) (he : IsNaturalUnitIntervalOrder e) (k : ℕ)
    (a b : Fin n) (hab : b.val = a.val + 1)
    (S : Gap n) (hs : ∀ j ∈ S, a.val + 1 < j.val ∨ j.val + 1 < a.val) :
    Sweep (paint e k) a b S (Finset V) := by
  refine ⟨gain a b,fun c C => shade C a b c,?_,?_,?_⟩
  · intro c hc
    exact gain_criterion he hab hc.1
  · intro c hc
    exact gain_balance he k hab hc.1
  · intro c hc u v huv C hC
    obtain ⟨hp,hk⟩ := hc
    obtain ⟨hm,hl⟩ := mem_filter.mp hC
    rw [(swap_pair huv).1] at hl
    have hr : (arrows e C c b a).card = (arrows e C c a b).card := by
      rcases huv with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact ((piece e he C (chain_path e he hm) c hp u v (by omega)
          (in_chain hm)).2.2 hl).symm
      · exact (piece e he C (chain_path e he hm) c hp u v (by omega)
          (fun x hx => (in_chain hm x hx).symm)).2.2 hl
    obtain ⟨h1,h2,h3⟩ := switch_gain huv hC
    refine ⟨⟨switch_proper hm hab hp,(switch_inv hm hab hr).trans hk⟩,
      switch_content he k hab hp huv hC,?_,?_,h3,?_,switch_hits k hm hab hs⟩
    · rw [h1]
      ext D
      simp only [mem_erase]
    · rw [h2]
      ext D
      simp only [mem_insert]
    ext x
    by_cases h : x ∈ C <;> simp [shade,h]

end Flip2509
end

section
open OMA.S_arxiv_2509_02841_c2 OMA.R_arxiv_2509_02841_c2_R1 MvPolynomial
namespace Flip2509
lemma initial :
  ∀ (V : Type) [PartialOrder V] [Fintype V] (n : ℕ) (e : V ≃ Fin n),
  IsNaturalUnitIntervalOrder e → ∀ (k : ℕ),
  let D := fun μ : n.Partition => (∑ i : Fin (μ.parts.sort (· ≥ ·)).length,
      ∑ j : Fin n with j.val < (μ.parts.sort (· ≥ ·)).get i, Finsupp.single j 1)
  let A := fun d : Fin n →₀ ℕ => {c : V → Fin n // (∀ x y, Incomparable x y → c x ≠ c y) ∧
      (∑ x, Finsupp.single (c x) 1) = d ∧ coloringInv e c = k}
  let B := fun (d : Fin n →₀ ℕ) (ν : n.Partition) =>
    {f : Fin (ν.parts.sort (· ≥ ·)).length → Finset (Fin n) //
      (∀ i, (f i).card = (ν.parts.sort (· ≥ ·)).get i) ∧
      (∑ i, ∑ j ∈ f i, Finsupp.single j 1) = d}
  let w := fun μ => Finsupp.weight Fin.val (D μ)
  ∀ (μ : n.Partition) (p : n.Partition → ℕ),
  (∀ ν, w ν < w μ → Nat.card (A (D ν)) = ∑ ξ, Nat.card (B (D ν) ξ) * p ξ) →
  ∀ d : Fin n →₀ ℕ, Finsupp.weight Fin.val d < w μ → Nat.card (A d) = ∑ ξ, Nat.card (B d ξ) * p ξ := by
  classical
  intro V _ _ n e he k D A B w μ p hp d hlt
  have ha (u : Fin n →₀ ℕ) :
      (coeff u (chromaticPolynomial e)).coeff k = (Nat.card (A u) : ℤ) :=
    content_coeff e u k
  have hb (u : Fin n →₀ ℕ) (ξ : n.Partition) :
      coeff u (esymmPart (Fin n) (Polynomial ℤ) ξ) =
        (Nat.card (B u ξ) : Polynomial ℤ) :=
    elem_content ξ u
  by_cases hd : d.degree = n
  · obtain ⟨ν, σ, hσ⟩ := degree_repr d hd
    change d = Finsupp.mapDomain σ (D ν) at hσ
    have hmin : w ν ≤ Finsupp.weight Fin.val d := by
      rw [hσ]
      simp only [w, D, Finsupp.mapDomain_finsetSum, Finsupp.mapDomain_single,
        map_sum, Finsupp.weight_single, one_smul]
      refine Finset.sum_le_sum fun i _ => ?_
      let m := (ν.parts.sort (· ≥ ·)).get i
      let S := Finset.univ.filter fun j : Fin n => j.val < m
      change (∑ j ∈ S, j.val) ≤ ∑ j ∈ S, (σ j).val
      have hc : (S.image σ).card = m := by
        rw [Finset.card_image_of_injective _ σ.injective]
        exact initial_card n m (row_bound ν i)
      have hs : (∑ j ∈ S.image σ, j.val) = ∑ j ∈ S, (σ j).val :=
        Finset.sum_image σ.injective.injOn
      rw [← hs]
      by_cases h : S.image σ = S
      · rw [h]
      · exact (initial_min _ m hc h).le
    have transfer (P : MvPolynomial (Fin n) (Polynomial ℤ)) (hs : P.IsSymmetric) :
        coeff d P = coeff (D ν) P := by
      conv_lhs => rw [hσ, ← hs σ, coeff_rename_mapDomain _ σ.injective]
    have hA : Nat.card (A d) = Nat.card (A (D ν)) := by
      apply Nat.cast_injective (R := ℤ)
      rw [← ha, ← ha, transfer _ (chromatic_symmetric e he)]
    rw [hA, hp ν (hmin.trans_lt hlt)]
    refine Finset.sum_congr rfl fun ξ _ => ?_
    have sym : (esymmPart (Fin n) (Polynomial ℤ) ξ).IsSymmetric := by
      intro τ
      simp only [esymmPart, rows_prod, map_prod, rename_esymm]
    apply congrArg (· * p ξ)
    apply Nat.cast_injective (R := Polynomial ℤ)
    rw [← hb, ← hb, transfer _ sym]
  · have hA : Nat.card (A d) = 0 := by
      apply Nat.cast_injective (R := ℤ)
      rw [← ha, coloring_degree e d hd, Polynomial.coeff_zero, Nat.cast_zero]
    rw [hA]
    symm
    refine Finset.sum_eq_zero fun ξ _ => ?_
    have hB : Nat.card (B d ξ) = 0 := by
      apply Nat.cast_injective (R := Polynomial ℤ)
      rw [← hb, elem_degree ξ d hd, Nat.cast_zero]
    rw [hB, zero_mul]
end Flip2509
end

open scoped Classical
open Finset OMA.S_arxiv_2509_02841_c2 OMA.R_arxiv_2509_02841_c2_R1
noncomputable section
namespace Flip2509
variable {n : ℕ} {V : Type} [PartialOrder V] [Fintype V]

lemma disjoint_transfer (e : V ≃ Fin n) (he : IsNaturalUnitIntervalOrder e)
    (k : ℕ) (p : n.Partition → ℕ) (w : ℕ)
    (hbase : ∀ d, Finsupp.weight Fin.val d < w →
      Tally (paint e k) d ∅ = ∑ ν, Tally (rowModel ν) d ∅ * p ν)
    (S : Gap n) (hs : S.Nonempty)
    (hgap : ¬∃ i ∈ S, ∃ j ∈ S, i.val + 1 = j.val) :
    ∀ d, Finsupp.weight Fin.val d ≤ w →
      Tally (paint e k) d S = ∑ ν, Tally (rowModel ν) d S * p ν := by
  induction S using Finset.induction_on with
  | empty => exact (not_nonempty_empty hs).elim
  | @insert a S ha ih =>
    intro d hd
    by_cases h : a.val + 1 < n
    · let b : Fin n := ⟨a.val + 1,h⟩
      have hab : b.val = a.val + 1 := rfl
      have hsep (j) (hj : j ∈ S) : a.val + 1 < j.val ∨ j.val + 1 < a.val := by
        have h1 : a.val + 1 ≠ j.val := fun h =>
          hgap ⟨a,mem_insert_self ..,j,mem_insert_of_mem hj,h⟩
        have h2 : j.val + 1 ≠ a.val := fun h =>
          hgap ⟨j,mem_insert_of_mem hj,a,mem_insert_self ..,h⟩
        have h3 : a ≠ j := by rintro rfl; contradiction
        omega
      refine lower hab (tally_layers (by omega) (colourSweep e he k a b hab S hsep))
        (weighted p (fun ν => tally_layers (by omega) (rowSweep ν a b hab S hsep)))
        w ?_ d hd
      intro t ht
      rcases S.eq_empty_or_nonempty with rfl|hs'
      · exact hbase t ht
      · apply ih hs' _ t ht.le
        rintro ⟨i,hi,j,hj,hij⟩
        exact hgap ⟨i,mem_insert_of_mem hi,j,mem_insert_of_mem hj,hij⟩
    · have hA (c) : ¬ (paint e k).bad c a := by
        intro hn
        let g (x : {x // (c x).val = a.val + 1}) : {x // (c x).val = a.val} :=
          False.elim (by have := x.property;omega)
        exact hn ⟨⟨g,by intro x;have := x.property;omega⟩,
          fun x => False.elim (by have := x.property;omega)⟩
      rw [tally_last _ a hA]
      symm
      refine sum_eq_zero fun ν _ => ?_
      have hB (f) : ¬ (rowModel ν).bad f a := by
        rintro ⟨i,b,_,hb,_⟩
        omega
      rw [tally_last _ a hB,zero_mul]
end Flip2509
end

open Flip2509
theorem OMA.solution : OMA.R_arxiv_2509_02841_c2_R1.H1 := by
  intro V _ _ n e he k D A B L R adj w μ p hp S hs hgap
  let F (d : W n) (c : V → Fin n) :=
    (∀ x y, Incomparable x y → c x ≠ c y) ∧
      (∑ x, Finsupp.single (c x) 1) = d ∧ coloringInv e c = k
  let G (d : W n) (ν : n.Partition) (f : Rows ν) :=
    (∀ i, (f i).card = (ν.parts.sort (· ≥ ·)).get i) ∧
      (∑ i, ∑ j ∈ f i, Finsupp.single j 1) = d
  have hf (d) (c) : F d c ↔ (paint e k).valid c ∧ (paint e k).content c = d := by
    simp only [F,paint,Proper]
    tauto
  have hg (d) (ν) (f) : G d ν f ↔ (rowModel ν).valid f ∧ (rowModel ν).content f = d := Iff.rfl
  have hbase (d : W n) (hd : Finsupp.weight Fin.val d < w μ) :
      Tally (paint e k) d ∅ = ∑ ν, Tally (rowModel ν) d ∅ * p ν := by
    refine (tally_empty (paint e k) d _ (hf d)).trans ?_
    refine (initial V n e he k μ p hp d hd).trans ?_
    exact sum_congr rfl fun ν _ => congrArg (· * p ν) (tally_empty _ d _ (hg d ν)).symm
  refine (tally_as_card (paint e k) (D μ) S _ (hf _)).symm.trans ?_
  refine (disjoint_transfer e he k p (w μ) hbase S hs hgap (D μ) le_rfl).trans ?_
  exact sum_congr rfl fun ν _ => congrArg (· * p ν) (tally_as_card _ (D μ) S _ (hg _ ν))
