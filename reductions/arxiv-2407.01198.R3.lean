import OMAStatements.S_arxiv_2407_01198

/-!
# Binary quotients and representatives modulo doubling for weighted cycles

Credit: @PythonProgrammer77

A maximum agreement coloring keeps half the degree at each vertex. When
a binary quotient is constant on the vertex weights, we transfer both
kinds of weights to its kernel and continue by induction on group order.
-/

namespace OMA.R_arxiv_2407_01198_R3
open OMA.S_arxiv_2407_01198 SimpleGraph Finset

/-- The first two orders. -/
def H1 : Prop :=
  ∀ (A : Type) [AddCommGroup A] [Fintype A], 2 ≤ Fintype.card A → Fintype.card A ≤ 3 →
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
      (wv : V → A) (we : Sym2 V → A), Fintype.card A + 1 ≤ G.minDegree →
      ∃ (u : V) (c : G.Walk u u), c.IsCycle ∧ cycleWeight G wv we c = 0

/-- The next three orders. -/
def H2 : Prop :=
  ∀ (A : Type) [AddCommGroup A] [Fintype A], 4 ≤ Fintype.card A → Fintype.card A ≤ 6 →
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
      (wv : V → A) (we : Sym2 V → A), Fintype.card A + 1 ≤ G.minDegree →
      ∃ (u : V) (c : G.Walk u u), c.IsCycle ∧ cycleWeight G wv we c = 0

/-- Only edge labels, in groups with no binary quotient. -/
def H3 : Prop :=
  ∀ (A : Type) [AddCommGroup A] [Fintype A], 7 ≤ Fintype.card A →
    (∀ f : A →+ ZMod 2, ¬ Function.Surjective f) →
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
      (we : Sym2 V → A), Fintype.card A + 1 ≤ G.minDegree →
      ∃ (u : V) (c : G.Walk u u), c.IsCycle ∧ (c.edges.map we).sum = 0

/-- The vertex labels include zero, use at most one representative per
coset of doubles and vary on every binary quotient. -/
def H4 : Prop :=
  ∀ (A : Type) [AddCommGroup A] [Fintype A], 7 ≤ Fintype.card A →
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
      (wv : V → A) (we : Sym2 V → A),
      (∃ x, wv x = 0) → (∃ x, wv x ≠ 0) →
      (∀ x y t, wv x - wv y = t + t → wv x = wv y) →
      (∀ f : A →+ ZMod 2, Function.Surjective f → ∃ x, f (wv x) ≠ 0) →
      Fintype.card A + 1 ≤ G.minDegree →
      ∃ (u : V) (c : G.Walk u u), c.IsCycle ∧ cycleWeight G wv we c = 0

variable {A V : Type} [AddCommGroup A]

/-- Pair the two ends of each edge in a walk. The only correction is at the boundary. -/
lemma walk_switch {G : SimpleGraph V}
    (wv wv' : V → A) (we we' : Sym2 V → A) (b : V → A) (a : A)
    (hv : ∀ x, wv' x = wv x - a - (b x + b x))
    (he : ∀ x y, G.Adj x y → we' s(x,y) = we s(x,y) + a + b x + b y)
    {x y : V} (p : G.Walk x y) :
    (p.support.tail.map wv').sum + (p.edges.map we').sum =
      (p.support.tail.map wv).sum + (p.edges.map we).sum + b x - b y := by
  induction p with
  | nil => simp
  | @cons u v z h q ih =>
    rw [Walk.support_cons,List.tail_cons, Walk.edges_cons, ← q.cons_tail_support]
    simp only [List.map_cons,List.sum_cons,hv,he _ _ h]
    rw [show wv v - a - (b v + b v) + (q.support.tail.map wv').sum +
          (we s(u,v) + a + b u + b v + (q.edges.map we').sum) =
        wv v + we s(u,v) + b u - b v +
          ((q.support.tail.map wv').sum + (q.edges.map we').sum) by abel,ih]
    abel

lemma switch_cycle {G : SimpleGraph V}
    (wv wv' : V → A) (we we' : Sym2 V → A) (b : V → A) (a : A)
    (hv : ∀ x, wv' x = wv x - a - (b x + b x))
    (he : ∀ x y, G.Adj x y → we' s(x,y) = we s(x,y) + a + b x + b y)
    {u : V} (p : G.Walk u u) :
    cycleWeight G wv' we' p = cycleWeight G wv we p := by
  unfold cycleWeight
  rw [walk_switch wv wv' we we' b a hv he p,add_sub_cancel_right]

lemma normalize (wv : V → A) (x₀ : V) :
    ∃ (b : V → A) (a : A) (w : V → A),
      (∀ x, w x = wv x - a - (b x + b x)) ∧ w x₀ = 0 ∧
      ∀ x y t, w x - w y = t + t → w x = w y := by
  classical
  let C (x : A) := Set.range (fun t : A => x - (t+t))
  let r (x : A) := Function.invFun C (C x)
  have hf (x : A) : C (r x) = C x := Function.invFun_eq ⟨x,rfl⟩
  have hr (x : A) : ∃ b : A, x - (b+b) = r x := by
    change r x ∈ C x
    rw [← hf x]
    exact ⟨0,by simp⟩
  choose t ht using hr
  refine ⟨fun x => t (wv x), r (wv x₀), fun x => r (wv x) - r (wv x₀),
    fun x => ?_,sub_self _,?_⟩
  · rw [sub_right_comm,ht]
  intro x y z e
  have h : r (wv x) - r (wv y) = z + z := by
    rw [← e]
    dsimp only
    abel
  have ee : C (wv x) = C (wv y) := by
    rw [← hf (wv x),← hf (wv y)]
    ext i
    constructor
    · rintro ⟨v,rfl⟩
      exact ⟨v-z,by rw [sub_eq_iff_eq_add.mp h]; abel⟩
    · rintro ⟨v,rfl⟩
      exact ⟨v+z,by rw [sub_eq_iff_eq_add.mp h]; abel⟩
  simp only [r,ee]

variable [Fintype V] [DecidableEq V]

lemma agreement (G : SimpleGraph V) [DecidableRel G.Adj] (f : Sym2 V → ZMod 2) :
    ∃ (b : V → ZMod 2) (H : SimpleGraph V) (_ : DecidableRel H.Adj),
      H ≤ G ∧ (∀ x y, H.Adj x y → f s(x,y) = b x + b y) ∧
      ∀ x, G.degree x ≤ 2 * H.degree x := by
  classical
  let a (b : V → ZMod 2) (x y : V) : ℕ :=
    if G.Adj x y ∧ f s(x,y) = b x + b y then 1 else 0
  have sym (b : V → ZMod 2) (x y : V) : a b x y = a b y x := by
    unfold a
    rw [Sym2.eq_swap (a := x) (b := y),add_comm (b x)]
    simp only [G.adj_comm x y]
  let cost (b : V → ZMod 2) := ∑ x, ∑ y, a b x y
  obtain ⟨b,_,hb⟩ := exists_max_image univ cost univ_nonempty
  let H : SimpleGraph V :=
    { Adj := fun x y => G.Adj x y ∧ f s(x,y) = b x + b y
      symm := ⟨fun x y h => ⟨h.1.symm,by rw [Sym2.eq_swap,h.2,add_comm]⟩⟩
      loopless := ⟨fun x h => G.loopless.irrefl x h.1⟩ }
  let : DecidableRel H.Adj := fun x y =>
    inferInstanceAs (Decidable (G.Adj x y ∧ f s(x,y) = b x + b y))
  refine ⟨b,H,inferInstance,fun _ _ h => h.1,fun _ _ h => h.2,?_⟩
  intro x
  let U := (univ : Finset V).erase x
  have split (c : V → ZMod 2) :
      cost c = (∑ i ∈ U, ∑ j ∈ U, a c i j) + 2 * ∑ j, a c x j := by
    unfold cost
    rw [← sum_erase_add _ _ (mem_univ x)]
    have hs (i : V) : ∑ j, a c i j = (∑ j ∈ U, a c i j) + a c x i := by
      rw [sym c x i]
      exact (sum_erase_add _ _ (mem_univ x)).symm
    have hr : ∑ i ∈ U, a c x i = ∑ j, a c x j := by
      have h0 : a c x x = 0 := by simp [a]
      exact (by simpa only [h0,add_zero,U] using sum_erase_add univ (a c x) (mem_univ x))
    change (∑ i ∈ U, ∑ j, a c i j) + _ = _
    rw [sum_congr (s₁ := U) rfl (fun i _ => hs i),sum_add_distrib,hr]
    omega
  let d := Function.update b x (b x + 1)
  have eq : (∑ i ∈ U, ∑ j ∈ U, a d i j) = ∑ i ∈ U, ∑ j ∈ U, a b i j := by
    refine sum_congr rfl fun i hi => sum_congr rfl fun j hj => ?_
    simp only [a,d,Function.update_of_ne (mem_erase.mp hi).1,
      Function.update_of_ne (mem_erase.mp hj).1]
  have mx := hb d (mem_univ _)
  rw [split d,split b,eq] at mx
  have cmp : ∀ u v z : ZMod 2, (if z = u + v then 1 else 0 : ℕ) +
      (if z = u + 1 + v then 1 else 0 : ℕ) = 1 := by decide
  have tot : (∑ j, a b x j) + (∑ j, a d x j) = G.degree x := by
    rw [← sum_add_distrib,← Nat.cast_id (G.degree x),G.degree_eq_sum_if_adj]
    refine sum_congr rfl fun j _ => ?_
    by_cases h : G.Adj x j
    · have hx : j ≠ x := h.ne.symm
      simpa only [a,d,Function.update_self,Function.update_of_ne hx,h,true_and,if_true]
        using cmp (b x) (b j) (f s(x,j))
    · simp [a,h]
  have dh : (∑ j, a b x j) = H.degree x := (H.degree_eq_sum_if_adj (R := ℕ) x).symm
  omega

omit [Fintype V] [DecidableEq V] in
lemma exists_edge (we : Sym2 V → A) (a : A) (b : V → A) :
    ∃ e : Sym2 V → A, ∀ x y, e s(x,y) = we s(x,y) + a + b x + b y := by
  refine ⟨Sym2.lift ⟨fun x y => we s(x,y) + a + b x + b y,?_⟩,fun x y => rfl⟩
  intro x y
  dsimp only
  rw [Sym2.eq_swap]
  abel

variable [Fintype A]

lemma binary_descent (G : SimpleGraph V) [DecidableRel G.Adj]
    (wv : V → A) (we : Sym2 V → A) (f : A →+ ZMod 2)
    (sf : Function.Surjective f) (hv : ∀ x, f (wv x) = 0)
    (hA : 4 ≤ Fintype.card A) (hG : Fintype.card A + 1 ≤ G.minDegree)
    (ih : ∀ (B : Type) [AddCommGroup B] [Fintype B], Fintype.card B < Fintype.card A →
      ∀ (H : SimpleGraph V) [DecidableRel H.Adj] (w : V → B) (e : Sym2 V → B),
        2 ≤ Fintype.card B → Fintype.card B + 1 ≤ H.minDegree →
        ∃ (u : V) (p : H.Walk u u), p.IsCycle ∧ cycleWeight H w e p = 0) :
    ∃ (u : V) (p : G.Walk u u), p.IsCycle ∧ cycleWeight G wv we p = 0 := by
  classical
  have : Nonempty V := by
    cases isEmpty_or_nonempty V with
    | inl h => rw [G.minDegree_of_subsingleton] at hG; omega
    | inr h => exact h
  obtain ⟨b,H,dec,hle,hgood,hhalf⟩ := agreement G (fun z => f (we z))
  choose t ht using fun x => sf (b x)
  let := Fintype.ofFinite ↥f.ker
  have card : 2 * Fintype.card ↥f.ker = Fintype.card A := by
    have eq := f.ker.index_mul_card
    rw [AddSubgroup.index_ker,AddMonoidHom.range_eq_top.mpr sf,
      Nat.card_congr AddSubgroup.topEquiv.toEquiv,Nat.card_zmod,
      Nat.card_eq_fintype_card,Nat.card_eq_fintype_card] at eq
    exact eq
  have hd : Fintype.card ↥f.ker + 1 ≤ H.minDegree := by
    apply H.le_minDegree_of_forall_le_degree
    intro x
    have := G.minDegree_le_degree x
    have := hhalf x
    omega
  let w : V → ↥f.ker := fun x =>
    ⟨wv x - 0 - (t x + t x),AddMonoidHom.mem_ker.mpr (by
      simp only [map_sub,map_add,hv,show ∀ u : ZMod 2, u + u = 0 by decide,sub_zero])⟩
  obtain ⟨e,he⟩ := exists_edge we 0 t
  let e' : Sym2 V → ↥f.ker := fun z => if h : e z ∈ f.ker then ⟨e z,h⟩ else 0
  have he' (x y : V) (h : H.Adj x y) :
      f.ker.subtype (e' s(x,y)) = we s(x,y) + 0 + t x + t y := by
    have hh : e s(x,y) ∈ f.ker := by
      rw [AddMonoidHom.mem_ker,he,map_add,map_add,map_add,map_zero,ht,ht,hgood x y h]
      exact (show ∀ u v : ZMod 2, u + v + 0 + u + v = 0 by decide) _ _
    unfold e'
    rw [dif_pos hh]
    exact he x y
  obtain ⟨u,p,hp,h0⟩ := ih ↥f.ker (by omega) H w e' (by omega) hd
  refine ⟨u,p.mapLe hle,(Walk.isCycle_mapLe hle).mpr hp,?_⟩
  have hh := congrArg f.ker.subtype h0
  rw [map_zero] at hh
  have hn : cycleWeight H (f.ker.subtype ∘ w) (f.ker.subtype ∘ e') p = 0 := by
    simpa only [cycleWeight,map_add,AddMonoidHom.map_list_sum,List.map_map] using hh
  rw [switch_cycle wv (f.ker.subtype ∘ w) we (f.ker.subtype ∘ e') t 0 (fun x => rfl) he' p] at hn
  simpa only [cycleWeight,Walk.support_mapLe_eq_support,Walk.edges_mapLe_eq_edges] using hn

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_arxiv_2407_01198.main := by
  intro h1 h2 h3 h4 A _ _ V _ _ G _ wv we ha hg
  classical
  induction k : Fintype.card A using Nat.strong_induction_on generalizing A G with
  | h k ih =>
    by_cases h : Fintype.card A ≤ 3
    · exact h1 A ha h V G wv we hg
    have hA : 4 ≤ Fintype.card A := by omega
    by_cases h6 : Fintype.card A ≤ 6
    · exact h2 A hA h6 V G wv we hg
    have h7 : 7 ≤ Fintype.card A := by omega
    obtain ⟨x₀⟩ : Nonempty V := by
      cases isEmpty_or_nonempty V with
      | inl emp => rw [G.minDegree_of_subsingleton] at hg; omega
      | inr n => exact n
    obtain ⟨b,a,w,hw,hz,hrep⟩ := normalize wv x₀
    obtain ⟨e,he⟩ := exists_edge we a b
    suffices hs : ∃ (u : V) (p : G.Walk u u), p.IsCycle ∧ cycleWeight G w e p = 0 by
      obtain ⟨u,p,hp,h0⟩ := hs
      exact ⟨u,p,hp,(switch_cycle wv w we e b a hw (fun x y _ => he x y) p).symm.trans h0⟩
    by_cases hf : ∃ f : A →+ ZMod 2, Function.Surjective f ∧ ∀ x, f (w x) = 0
    · obtain ⟨f,sf,hf⟩ := hf
      apply binary_descent G w e f sf hf hA hg
      intro B _ _ lt H _ w' e' hb hh
      exact ih (Fintype.card B) (by omega) B H w' e' hb hh rfl
    push Not at hf
    by_cases ht : ∃ x, w x ≠ 0
    · exact h4 A h7 V G w e ⟨x₀,hz⟩ ht hrep hf hg
    push Not at ht
    have hn : ∀ f : A →+ ZMod 2, ¬ Function.Surjective f := by
      intro f sf
      obtain ⟨x,hx⟩ := hf f sf
      exact hx (by rw [ht,map_zero])
    obtain ⟨u,p,hp,h0⟩ := h3 A h7 hn V G e hg
    refine ⟨u,p,hp,?_⟩
    have z (l : List V) : (l.map w).sum = 0 := by
      induction l with
      | nil => rfl
      | cons x l ih => simp only [List.map_cons,List.sum_cons,ht,ih,add_zero]
    rw [cycleWeight,z,zero_add,h0]

end OMA.R_arxiv_2407_01198_R3
