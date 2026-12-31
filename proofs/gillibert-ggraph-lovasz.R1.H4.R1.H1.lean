import OMAReductions.R_gillibert_ggraph_lovasz_R1_H4_R1

-- Credit: @ArneDeutsch
/- Based on the G-graph conjecture of Luc Gillibert and Claude Opus 5.5,
https://github.com/Gillibert/ConjecturesGillibert/blob/main/ggraph_lovasz_conjecture.tex.
Lean statement by @cenyejinxi. Developed with OpenAI Codex. -/

section
/- Equal cyclic orders give a matching between any two layers by Hall's theorem. -/
open OMA.S_gillibert_ggraph_lovasz
open scoped Classical
open Finset
namespace Gillibert.Core
variable {G : Type} [Group G] {S : Set G}

theorem count_layer [Fintype G] (s : S) (D : Finset (Cycles (s : G))) :
    (univ.filter fun x : G => (Quotient.mk _ x : Cycles (s : G)) ∈ D).card =
      D.card * orderOf (s : G) := by
  rw [← sum_card_fiberwise_eq_card_filter]
  refine sum_const_nat fun c _ => ?_
  obtain ⟨z,rfl⟩ := Quotient.exists_rep c
  rw [← Fintype.card_subtype,← Nat.card_eq_fintype_card,← Nat.card_zpowers]
  exact Nat.card_congr ((Equiv.mulRight z⁻¹).subtypeEquiv fun x => by
    rw [eq_comm,Quotient.eq,QuotientGroup.rightRel_apply]; rfl)

theorem layer_matching [Finite G] (s t : S) (eq : orderOf (s : G) = orderOf (t : G)) :
    ∃ f : Cycles (s : G) → Cycles (t : G), Function.Injective f ∧ ∀ c, ∃ x : G,
      Quotient.mk _ x = c ∧ Quotient.mk _ x = f c := by
  let _ := Fintype.ofFinite G
  let _ := Fintype.ofFinite (Cycles (t:G))
  refine (Fintype.all_card_le_filter_rel_iff_exists_injective
    fun (c : Cycles (s:G)) (d : Cycles (t:G)) =>
      ∃ x : G, Quotient.mk _ x = c ∧ Quotient.mk _ x = d).mp fun D => ?_
  apply Nat.le_of_mul_le_mul_right _ (orderOf_pos (s : G))
  rw [← count_layer s D,eq,← count_layer t]
  exact card_le_card fun x hx => mem_filter.mpr ⟨mem_univ _,mem_filter.mpr
    ⟨mem_univ _,Quotient.mk _ x,(mem_filter.mp hx).2,x,rfl,rfl⟩⟩

end Gillibert.Core
end

section
/- To order the vertices, take a longest trail in the directed multigraph whose arcs are the
vertices, arc v running from the class of f⁻¹ v to the class of v. In-degrees equal out-degrees,
so the trail is closed, and by the linking hypothesis it uses every arc. -/
open scoped Classical
open Finset
namespace Gillibert.Core

theorem switch_path {V A : Type} [Finite V] [DecidableEq V] [Nonempty V] {Γ : SimpleGraph V}
    (f : Equiv.Perm V) (c : V → A)
    (edge : ∀ i j, c i = c j → Γ.Adj i (f j))
    (linked : ∀ P : V → Prop, (∀ v, P v ↔ P (f v)) →
      (∀ i j, c i = c j → (P i ↔ P j)) → ∀ i j, P i → P j) :
    ∃ (u v : V) (p : Γ.Walk u v), p.IsHamiltonian := by
  let _ := Fintype.ofFinite V
  let l := fun v => c (f.symm v)
  obtain ⟨i₀⟩ := ‹Nonempty V›
  let T := {s : {s : List V // s.Nodup} // ∃ x y, x :: s.1.map c = s.1.map l ++ [y]}
  have : Nonempty T := ⟨⟨⟨[],List.nodup_nil⟩,c i₀,c i₀,rfl⟩⟩
  obtain ⟨⟨⟨s,nd⟩,x,y,tr⟩,mt⟩ := Finite.exists_max fun s : T => s.1.1.length
  have incoming (a b) (u : List V) (p : a :: u.map c = u.map l ++ [b]) (perm : s.Perm u)
      (i) (h : c i = a) : i ∈ s := by
    by_contra miss
    have := mt ⟨⟨i::u,List.nodup_cons.mpr ⟨fun h => miss (perm.mem_iff.mpr h),
      perm.nodup_iff.mp nd⟩⟩,l i,b,by simp [h,p]⟩
    simp [perm.length_eq] at this
  have closes : x = y := by
    by_contra ne
    let g (a : A) : ℕ := if a = x then 1 else 0
    have h := congrArg (fun L => (L.map g).sum) tr
    have le := sum_le_sum_of_subset (f := fun i => g (l i)) (subset_univ s.toFinset)
    rw [Equiv.sum_comp f.symm (fun i => g (c i)),
      ← sum_subset (f := fun i => g (c i)) (subset_univ s.toFinset) fun i _ hi =>
        if_neg fun e => hi (List.mem_toFinset.mpr (incoming _ _ _ tr (.refl _) i e)),
      List.sum_toFinset _ nd,List.sum_toFinset _ nd] at le
    simp [g,Ne.symm ne,Function.comp_def] at h le
    omega
  subst y
  have rot (u) (h : s.IsRotated u) : u.map c = (u.map l).rotate 1 := by
    obtain ⟨n,rfl⟩ := h
    have : s.map c = (s.map l).rotate 1 := by
      cases s with
      | nil => rfl
      | cons a t =>
        simp at tr ⊢
        exact tr.1 ▸ tr.2
    simp [List.map_rotate,this,List.rotate_rotate,Nat.add_comm]
  have perm : (s.map c).Perm (s.map l) := rot s (.refl s) ▸ List.rotate_perm _ _
  have back (i) (h : c i ∈ s.map c) : i ∈ s := by
    obtain ⟨k,hk,e⟩ := List.mem_map.mp (perm.mem_iff.mp h)
    obtain ⟨p,q,rfl⟩ := List.append_of_mem hk
    exact incoming (l k) (l k) (k::q ++ p)
      (by simpa using congrArg (l k :: ·) (rot _ List.isRotated_append))
      List.perm_append_comm i e.symm
  obtain ⟨j,hj⟩ :=
    List.exists_mem_of_length_pos (mt ⟨⟨[i₀],List.nodup_singleton _⟩,l i₀,c i₀,rfl⟩)
  have step (k) (hk : f k ∈ s) : k ∈ s :=
    back k (perm.mem_iff.mpr (List.mem_map.mpr ⟨f k,hk,by simp [l]⟩))
  have fwd : Set.MapsTo f {v | v ∈ s} {v | v ∈ s} :=
    Equiv.Perm.perm_symm_mapsTo_iff_mapsTo.mp fun v hv => step _ (by simpa using hv)
  refine path_of_order s (List.ne_nil_of_mem hj) (List.isChain_iff_getElem.mpr fun n hn => ?_) nd
    fun v => linked (· ∈ s) (fun v => ⟨(fwd ·),step v⟩)
      (fun a b e => ⟨fun h => back b (e ▸ List.mem_map_of_mem h),
        fun h => back a (e ▸ List.mem_map_of_mem h)⟩) j v hj
  have e : c s[n] = l s[n+1] := by
    have := List.getElem_of_eq (rot s (.refl s)) (i := n) (by simp; omega)
    simpa [List.getElem_rotate,Nat.mod_eq_of_lt hn] using this
  simpa using edge _ (f.symm s[n+1]) e

end Gillibert.Core
end

section
/- Match each layer with the next one by a permutation f of the vertices, and let the class of a
vertex be its set of neighbours in the next layer. Where the two cyclic subgroups permute, these
classes give complete bipartite graphs, so switch_path applies. -/
open OMA.S_gillibert_ggraph_lovasz Gillibert Gillibert.Core
open scoped Classical Pointwise

theorem OMA.solution : OMA.R_gillibert_ggraph_lovasz_R1_H4_R1.H1 := by
  intro G grp fin S nt hc vt σ cyc b perm
  have := finite_vertex (S := S)
  have := hc.nonempty
  have ne (s : S) := cyc.apply_ne Set.nontrivial_univ (Set.mem_univ s)
  choose e he using fun s : S => layer_matching s (σ s) (General.equal_orders vt s (σ s))
  let f := Equiv.ofBijective _
    (Finite.injective_iff_bijective.mp (σ.injective.sigma_map fun s => (he s).1))
  let c (v : Vertex G S) := {w | w.1 = σ v.1 ∧ (gGraph G S).Adj v w}
  have hf (v) : f v ∈ c v := ⟨rfl,(ne v.1).symm,(he v.1).2 v.2⟩
  have sub (v u w : Vertex G S) (e : v.1 = u.1) (good : v.1 ≠ b) (h : w ∈ c v) (k : w ∈ c u) :
      c u ⊆ c v := by
    rintro q ⟨hq,_,z,huz,hqz⟩
    obtain ⟨hw,hvw,x,hvx,hwx⟩ := h
    obtain ⟨-,-,y,huy,hwy⟩ := k
    have hqw : q.1 = w.1 := by rw [hq,hw,e]
    have ab : z*x⁻¹ ∈
        (Subgroup.zpowers (v.1:G) : Set G) * (Subgroup.zpowers (σ v.1:G) : Set G) :=
      ⟨z*y⁻¹,by
          rw [e]
          exact QuotientGroup.rightRel_apply.mp (Quotient.exact (huy.trans huz.symm)),
        y*x⁻¹,
        hw ▸ QuotientGroup.rightRel_apply.mp (Quotient.exact (hwx.trans hwy.symm)),
        by group⟩
    rw [perm _ good,← hw,← hqw] at ab
    refine ⟨e ▸ hq,?_⟩
    have := (adj_iff_product v.1 q.1 x z).mpr ⟨hqw ▸ hvw,ab⟩
    rwa [(point_rep_iff v x).mpr hvx,(point_rep_iff q z).mpr hqz] at this
  refine switch_path f c (fun i j e => (show f j ∈ c i from e.symm ▸ hf j).2) ?_
  intro P matchP color v w
  let p (x : G) (s : S) : Vertex G S := ⟨s,Quotient.mk _ x⟩
  have same (x : G) (t : S) : P (p x t) ↔ P (p x b) := by
    obtain ⟨n,h⟩ := cyc.exists_pow_eq' (Set.toFinite _) (Set.mem_univ t) (Set.mem_univ b)
    induction n generalizing t with
    | zero => rw [show t = b from h]
    | succ n ih =>
      by_cases good : t = b
      · rw [good]
      refine Iff.trans ?_ (ih (σ t) h)
      obtain ⟨u,hu⟩ := f.surjective (p x (σ t))
      have hw : p x (σ t) ∈ c (p x t) := ⟨rfl,adj_point _ _ _ (ne t).symm⟩
      have hw' := hu ▸ hf u
      have e : t = u.1 := σ.injective hw'.1
      exact (color _ u (Set.Subset.antisymm (sub u _ _ e.symm (e ▸ good) hw' hw)
        (sub _ u _ e good hw hw'))).trans (hu ▸ matchP u)
  obtain ⟨walk⟩ := hc.preconnected v w
  induction walk with
  | nil => exact id
  | @cons a a' _ adj _ ih =>
    obtain ⟨_,x,ha,hb⟩ := adj
    have h := (same x a.1).trans (same x a'.1).symm
    simp only [p,ha,hb] at h
    exact fun k => ih (h.mp k)

end
