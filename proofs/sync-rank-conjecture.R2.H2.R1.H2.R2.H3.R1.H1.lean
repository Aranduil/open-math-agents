import OMAReductions.R_sync_rank_conjecture_R2_H2_R1_H2_R2_H3_R1

-- Credit: @iKzN with OpenAI Codex
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/58a8547197fadd5636e0b2c0452e998b1e1be58b/reductions/sync-rank-conjecture.R2.H2.R1.H2.R2.lean
-- Credit: @Cube-Oakley for the private helpers horizon, lift_bound,
-- run_append, same_class and route, reproduced here in their own namespace.
-- The route argument there credits @remuonageru.

/-
Use pullbacks of rational-valued functions, in reverse word order.
V imposes zero sums only on minimum-size classes. U also requires
those constraints up to length e+l+1, where e = n-dr. The local
interpolation in coords is possible as long as all classes retain at
least d states up to length e+2l+1. It shows codim_V(U) ≤ e+l.
Stabilization would then make the tests valid for all words, whereas
a minimum word followed by a path to a nonzero coordinate breaks them.
-/

namespace LinearFibre
open OMA.S_sync_rank_conjecture Finset Module
variable {n k : ℕ}

private lemma horizon (F : List (Fin k) → (Fin n → ℚ) →ₗ[ℚ] (Fin n → ℚ))
    (nil : ∀ x, F [] x = x)
    (step : ∀ a w x, F (a :: w) x = F w (F [a] x))
    (V : Submodule ℚ (Fin n → ℚ)) (L : ℕ)
    (W : ℕ → Submodule ℚ (Fin n → ℚ))
    (mem : ∀ i x, x ∈ W i ↔ ∀ w : List (Fin k), w.length ≤ i → F w x ∈ V)
    (budget : finrank ℚ V ≤ finrank ℚ (W (L+1)) + L)
    (x) (hx : x ∈ W (L+1)) (w) : F w x ∈ V := by
  by_contra bad
  have anti : Antitone W := fun i j le x hx =>
    (mem _ _).mpr fun w h => (mem _ _).mp hx w (h.trans le)
  have lose (i) (hi : i ≤ L+1) : finrank ℚ (W i) + i ≤ finrank ℚ V := by
    induction i with
    | zero => exact Submodule.finrank_mono fun x hx => nil x ▸ (mem _ _).mp hx [] le_rfl
    | succ j ih =>
      have : W (j+1) < W j := by
        refine ⟨anti j.le_succ, fun back => bad ?_⟩
        have all (w : List (Fin k)) : ∀ y ∈ W j, F w y ∈ V := by
          induction w with
          | nil => exact fun y hy => (mem _ _).mp hy [] j.zero_le
          | cons a w ih =>
            intro y hy
            rw [step]
            exact ih _ ((mem _ _).mpr fun u hu =>
              step a u y ▸ (mem _ _).mp (back hy) _ (Nat.succ_le_succ hu))
        exact all w x (anti (by omega) hx)
      have := Submodule.finrank_lt_finrank_of_lt this
      have := ih (by omega)
      omega
  have := lose _ le_rfl
  omega

/-- If all vectors of V can be copied on B from U, at most one
dimension per remaining coordinate is lost. -/
private lemma lift_bound (V U : Submodule ℚ (Fin n → ℚ)) (B : Finset (Fin n))
    (lift : ∀ x ∈ V, ∃ y ∈ U, ∀ i ∈ B, x i = y i) :
    finrank ℚ V ≤ finrank ℚ U + (n - B.card) := by
  let r := LinearMap.funLeft ℚ ℚ (Subtype.val : B → Fin n)
  have le : V ≤ U ⊔ LinearMap.ker r := fun x hx => by
    obtain ⟨y,hy,eq⟩ := lift x hx
    exact Submodule.mem_sup.mpr
      ⟨y,hy,x-y,funext fun i => sub_eq_zero.mpr (eq _ i.2),add_sub_cancel _ _⟩
  have rk := r.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr (LinearMap.funLeft_surjective_of_injective _ _ _
    Subtype.val_injective),finrank_top,finrank_pi,finrank_pi,Fintype.card_coe,Fintype.card_fin] at rk
  have := (Submodule.finrank_mono le).trans (Submodule.finrank_add_le_finrank_add_finrank U _)
  omega

private theorem run_append (δ : Aut n k) (u v : List (Fin k)) (x : Fin n) :
    act δ (u ++ v) x = act δ v (act δ u x) := List.foldl_append

/-- Every word induces a permutation of the classes. Prepending it
cannot increase the number of classes or identify two of them. -/
private theorem same_class (δ : Aut n k) (m : List (Fin k))
    (fixed : ∀ x y, (∃ v, act δ v x = act δ v y) → act δ m x = act δ m y)
    (w : List (Fin k)) (x y : Fin n) :
    act δ m (act δ w x) = act δ m (act δ w y) ↔ act δ m x = act δ m y := by
  let s := Setoid.ker (act δ m)
  let σ : Quotient s → Quotient s := fun q => ⟦act δ w q.out⟧
  have ref (a b) (h : act δ m (act δ w a) = act δ m (act δ w b)) : (⟦a⟧ : Quotient s) = ⟦b⟧ :=
    Quotient.sound (fixed a b ⟨w ++ m,by simpa only [run_append] using h⟩)
  have sur : σ.Surjective := Finite.surjective_of_injective fun p q h => by
    simpa using ref _ _ (Quotient.exact h)
  have rep (a) : σ ⟦a⟧ = ⟦act δ w a⟧ := by
    obtain ⟨q,hq⟩ := sur ⟦act δ w a⟧
    rwa [q.out_eq.symm.trans (ref _ _ (Quotient.exact hq))] at hq
  exact ⟨fun h => Quotient.exact (ref x y h),
    fun h => Quotient.exact ((rep x).symm.trans ((congrArg σ (Quotient.sound h)).trans (rep y)))⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/3363936c5b4334425e7398e2707b856b2cd8e2f5/reductions/sync-rank-conjecture.R2.H2.R1.lean#L114-L170 (via LTS Wiki)
-- Use the shortest route argument of @remuonageru on classes.
/-- A shortest route avoids the target classes before its end. No class is visited twice. -/
private lemma route (δ : Aut n k) (g : Fin n → Fin n)
    (stable : ∀ w x y, g (act δ w x) = g (act δ w y) ↔ g x = g y)
    (hc : ∀ p q, ∃ w, act δ w p = q)
    (B : Finset (Fin n)) (x y : Fin n) (hb : g y ∈ B) :
    ∃ w : List (Fin k), g (act δ w x) ∈ B ∧ w.length ≤ (univ.image g \ B).card := by
  classical
  have ex : ∃ t, ∃ w : List (Fin k), w.length = t ∧ g (act δ w x) ∈ B := by
    obtain ⟨w,hw⟩ := hc x y
    exact ⟨_,w,rfl,hw.symm ▸ hb⟩
  obtain ⟨w,len,hw⟩ := Nat.find_spec ex
  have best (v) (hv : g (act δ v x) ∈ B) : w.length ≤ v.length :=
    len.le.trans (Nat.find_min' ex ⟨v,rfl,hv⟩)
  refine ⟨w,hw,?_⟩
  let z (i : ℕ) := g (act δ (w.take i) x)
  have distinct (i j : ℕ) (lt : i < j) (le : j < w.length) (h : z i = z j) : False := by
    have := best (w.take i ++ w.drop j) (by
      rwa [run_append,(stable _ _ _).mpr h,← run_append,List.take_append_drop])
    rw [List.length_append,List.length_take,List.length_drop] at this
    omega
  rw [← card_range w.length]
  refine card_le_card_of_injOn z (fun i hi => ?_) fun i hi j hj e => ?_
  · have lt := mem_range.mp hi
    refine mem_sdiff.mpr ⟨mem_image_of_mem _ (mem_univ _),fun h => ?_⟩
    have := best _ h
    rw [List.length_take] at this
    omega
  exact ((lt_trichotomy i j).resolve_left fun l => distinct _ _ l (mem_range.mp hj) e).resolve_right
    fun l => distinct _ _ l (mem_range.mp hi) e.symm

/-- A word takes a small fibre onto the whole fibre of its image. -/
private lemma tests (δ : Aut n k) (g : Fin n → Fin n) (d L l : ℕ)
    (stable : ∀ w x y, g (act δ w x) = g (act δ w y) ↔ g x = g y)
    (many : ∀ w : List (Fin k), w.length ≤ L+1+l → ∀ i ∈ univ.image g,
      d ≤ ((univ.image (act δ w)).filter fun x => g x = i).card)
    (x : Fin n) (w : List (Fin k)) (hw : w.length ≤ L+1+l)
    (h : (univ.filter fun p => g p = g (act δ w x)).card = d) :
    (univ.filter fun p => g p = g x).image (act δ w) =
      univ.filter fun p => g p = g (act δ w x) := by
  refine eq_of_subset_of_card_le (image_subset_iff.mpr fun q hq => by simpa [stable] using hq)
    (h.le.trans ((many w hw (g (act δ w x)) (mem_image_of_mem _ (mem_univ _))).trans
      (card_le_card fun p hp => ?_)))
  obtain ⟨h1,h2⟩ := mem_filter.mp hp
  obtain ⟨q,_,rfl⟩ := mem_image.mp h1
  exact mem_image_of_mem _ (by simpa [stable] using h2)

/-- Interpolate arbitrary data on d-1 representatives of each large
class. The last representative balances the pullback. Small classes
retain all coordinates because the input already sums to zero there. -/
private lemma coords (δ : Aut n k) (g : Fin n → Fin n) (d L l : ℕ) (hd : 2 ≤ d)
    (stable : ∀ w x y, g (act δ w x) = g (act δ w y) ↔ g x = g y)
    (hc : ∀ x y, ∃ w, act δ w x = y)
    (many : ∀ w : List (Fin k), w.length ≤ L+1+l → ∀ i ∈ univ.image g,
      d ≤ ((univ.image (act δ w)).filter fun x => g x = i).card) :
    let I := univ.image g
    let C := fun i => univ.filter fun x => g x = i
    (∀ i ∈ I, d ≤ (C i).card) → (∃ i ∈ I, (C i).card = d) →
    (I.filter fun i => d < (C i).card).card = l →
    ∀ i ∈ I, ∃ B ⊆ C i, B.card + (if d < (C i).card then 1 else 0) = d ∧
      ∀ x : Fin n → ℚ, ((C i).card = d → (∑ p ∈ C i, x p) = 0) →
      ∃ y : Fin n → ℚ, (∀ p ∈ B, y p = x p) ∧
        ∀ a : Fin n, (C (g a)).card = d → ∀ w : List (Fin k), w.length ≤ L+1 →
          g (act δ w a) = i → (∑ p ∈ C (g a), y (act δ w p)) = 0 := by
  intro I C low someClass count i hi
  have onto := tests δ g d L l stable many
  have push (a w) (ha : (C (g a)).card = d) (hw : w.length ≤ L+1+l)
      (ht : (C (g (act δ w a))).card = d) (y : Fin n → ℚ) :
      ∑ p ∈ C (g a), y (act δ w p) = ∑ q ∈ C (g (act δ w a)), y q := by
    have eq := onto a w hw ht
    have inj : Set.InjOn (act δ w) ↑(C (g a)) := card_image_iff.mp (by rw [eq,ht,ha])
    exact (sum_image (f := y) inj).symm.trans (congrArg (fun s => ∑ q ∈ s, y q) eq)
  by_cases small : (C i).card = d
  · refine ⟨C i,Subset.rfl,by simp [small],fun x hx => ⟨x,fun _ _ => rfl,fun a ha w hw he => ?_⟩⟩
    rw [push a w ha (by omega) (by rw [he]; exact small),he]
    exact hx small
  let T := I.filter fun j => (C j).card = d
  have ct : I \ T = I.filter fun j => d < (C j).card := by
    rw [← filter_not]
    exact filter_congr fun j hj => by have := low j hj; omega
  obtain ⟨z,hz,hzc⟩ := someClass
  obtain ⟨b,_,eb⟩ := mem_image.mp hi
  obtain ⟨q,_,hq⟩ := mem_image.mp hz
  obtain ⟨v,hv,len⟩ := route δ g stable hc T b q (by rw [hq]; exact mem_filter.mpr ⟨hz,hzc⟩)
  have len' : v.length ≤ l := len.trans_eq ((congrArg card ct).trans count)
  let J := C (g (act δ v b))
  have sz : J.card = d := (mem_filter.mp hv).2
  have hits : (C i).image (act δ v) = J := by
    rw [← eb]
    exact onto b v (by omega) sz
  obtain ⟨S,sub,inj,img⟩ := exists_subset_injOn_image_eq_of_surjOn (f := act δ v) ↑(C i) J
    (by rw [← hits,coe_image]; exact Set.surjOn_image _ _)
  obtain ⟨c,hcS⟩ : S.Nonempty := by
    rw [← image_nonempty (f := act δ v),img,← card_pos]; omega
  refine ⟨S.erase c,fun p hp => sub (mem_of_mem_erase hp),?_,fun x _ => ?_⟩
  · rw [if_pos (lt_of_le_of_ne (low i hi) (Ne.symm small)),card_erase_add_one hcS,
      ← card_image_iff.mpr inj,img,sz]
  let u := Function.update x c (-∑ p ∈ S.erase c, x p)
  let f := Function.extend (fun p : S => act δ v p) (fun p => u p) 0
  have hf (p) (hp : p ∈ S) : f (act δ v p) = u p :=
    (Set.injOn_iff_injective.mp inj).extend_apply _ _ ⟨p,hp⟩
  have hu (p) (hp : p ∈ S.erase c) : u p = x p := Function.update_of_ne (ne_of_mem_erase hp) _ _
  have zero : ∑ p ∈ J, f p = 0 := by
    rw [← img,sum_image inj,sum_congr rfl hf,← sum_erase_add S u hcS,sum_congr rfl hu]
    simp [u]
  refine ⟨fun p => f (act δ v p),fun p hp => (hf p (mem_of_mem_erase hp)).trans (hu p hp),
    fun a ha w hw he => ?_⟩
  have tag : g (act δ (w ++ v) a) = g (act δ v b) := by
    rw [run_append]
    exact (stable v _ _).mpr (he.trans eb.symm)
  simp only [← run_append]
  rw [push a (w ++ v) ha (by rw [List.length_append]; omega) (by rw [tag]; exact sz),tag]
  exact zero

private lemma imbalance (g : Fin n → Fin n) (i p : Fin n)
    (hi : 1 < (univ.filter fun x => g x = i).card) (hp : g p = i) :
    ∃ f : Fin n → ℚ, f p = 1 ∧ ∀ j, (∑ x ∈ univ with g x = j, f x) = 0 := by
  obtain ⟨q,hq,ne⟩ := exists_mem_ne hi p
  refine ⟨fun x => (if x = p then 1 else 0) - (if x = q then 1 else 0),by simp [ne.symm],fun j => ?_⟩
  simp [sum_sub_distrib,hp,(mem_filter.mp hq).2]

end LinearFibre

section
open OMA.S_sync_rank_conjecture Finset Module LinearFibre

theorem OMA.solution : OMA.R_sync_rank_conjecture_R2_H2_R1_H2_R2_H3_R1.H1 := by
  intro n k δ m d hd hc fixed I C low someClass l
  classical
  let g := act δ m
  have stable : ∀ w x y, g (act δ w x) = g (act δ w y) ↔ g x = g y := same_class δ m fixed
  let L := n - d * rank δ m + l
  by_contra! deny
  have many (w : List (Fin k)) (hw : w.length ≤ L+1+l) (i) (hi : i ∈ I) :
      d ≤ ((univ.image (act δ w)).filter fun x => g x = i).card :=
    deny w (by unfold L at hw; omega) i hi
  choose! B sub num extn using coords δ g d L l hd stable hc many low someClass rfl
  let A := I.biUnion B
  have bound : n - A.card ≤ L := by
    have dis : (I : Set (Fin n)).PairwiseDisjoint B := fun i hi j hj ne =>
      disjoint_left.mpr fun p hp hq =>
        ne ((mem_filter.mp (sub i hi hp)).2.symm.trans (mem_filter.mp (sub j hj hq)).2)
    have count : (∑ i ∈ I, ((B i).card + if d < (C i).card then 1 else 0)) = I.card * d :=
      sum_const_nat num
    rw [sum_add_distrib,← card_biUnion dis,sum_boole,mul_comm] at count
    change A.card + l = d * rank δ m at count
    unfold L
    omega
  let V : Submodule ℚ (Fin n → ℚ) :=
    ⨅ i ∈ I, ⨅ _ : (C i).card = d, LinearMap.ker (∑ p ∈ C i, LinearMap.proj p)
  have memV (x) : x ∈ V ↔ ∀ i ∈ I, (C i).card = d → (∑ p ∈ C i, x p) = 0 := by simp [V]
  let F (w : List (Fin k)) := LinearMap.funLeft ℚ ℚ (act δ w.reverse)
  have step (a w x) : F (a :: w) x = F w (F [a] x) := by
    ext p
    simp [F,run_append,LinearMap.funLeft_apply]
  let W (i : ℕ) : Submodule ℚ (Fin n → ℚ) := ⨅ w : List (Fin k), ⨅ _ : w.length ≤ i, V.comap (F w)
  have mem (i x) : x ∈ W i ↔ ∀ w : List (Fin k), w.length ≤ i → F w x ∈ V := by simp [W]
  have lift (x) (hx : x ∈ V) : ∃ y ∈ W (L+1), ∀ p ∈ A, x p = y p := by
    choose! Z agree ok using fun i hi => extn i hi x ((memV x).mp hx i hi)
    refine ⟨fun p => Z (g p) p,(mem _ _).mpr fun w hw => (memV _).mpr fun i hi eq => ?_,fun p hp => ?_⟩
    · obtain ⟨a,_,rfl⟩ := mem_image.mp hi
      refine (sum_congr rfl fun p hp => ?_).trans
        (ok _ (mem_image_of_mem _ (mem_univ _)) a eq w.reverse (by simpa) rfl)
      exact congrFun (congrArg Z ((stable w.reverse p a).mpr (mem_filter.mp hp).2)) _
    obtain ⟨i,hi,hb⟩ := mem_biUnion.mp hp
    exact (agree i hi p hb).symm.trans (congrFun (congrArg Z (mem_filter.mp (sub i hi hb)).2.symm) p)
  have budget := (lift_bound V (W (L+1)) A lift).trans (Nat.add_le_add_left bound _)
  obtain ⟨i,hi,eq⟩ := someClass
  have sz := num i hi
  obtain ⟨p,hp⟩ := card_pos.mp (show 0 < (B i).card by split at sz <;> omega)
  obtain ⟨x,one,zero⟩ := imbalance g i p (show 1 < (C i).card by omega) (mem_filter.mp (sub i hi hp)).2
  obtain ⟨y,hy,copy⟩ := lift x ((memV x).mpr fun j _ _ => zero j)
  obtain ⟨v,hv⟩ := hc i p
  have bad := (memV _).mp (horizon F (fun _ => rfl) step V L W mem budget y hy (m ++ v).reverse) i hi eq
  have all (q) (hq : q ∈ C i) : F (m ++ v).reverse y q = 1 := by
    change y (act δ (m ++ v).reverse.reverse q) = 1
    rw [List.reverse_reverse,run_append,(mem_filter.mp hq).2,hv,
      ← copy p (mem_biUnion.mpr ⟨i,hi,hp⟩),one]
  rw [sum_congr rfl all] at bad
  simp [eq] at bad
  omega

end
