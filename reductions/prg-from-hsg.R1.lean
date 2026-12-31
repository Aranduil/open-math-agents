import OMAStatements.S_prg_from_hsg

-- Reduction prg-from-hsg.R1 of Do hitting-set generators imply pseudorandom generators (cryptographic regime)?
-- Credit: @MonMothma1ABY
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_prg_from_hsg_R1

open OMA.S_prg_from_hsg
open scoped BigOperators
open Finset

/-
First, polynomial lists of tests can be counted by valid circuits. Hitting a
threshold near the mean implies a bound for each such list. Exponential
weights give one distribution on the seeds working for all the tests at a
fixed size and accuracy. Complementation supplies the upper bound. Those
weights may be inefficient to sample.

H1 asks for much less accuracy from an efficient sampler. H2 implements
the independent blocks. To amplify, approximate a difference of translated
averages by a short list in mean square. Swapping the two translates shows
the comparison has uniform probability at least half. The weak mass bound
therefore contracts the oscillation, and the mean stays fixed. Finally use
one diagonal sequence for all exponents.
-/

/-- From unrestricted weights on a short-seed image to a uniform weak sampler.
For events of density at least half, only a
lower bound on the fraction of hitting seeds is required. The product of
this bound and the number of blocks must grow faster than log n. -/
def H1 : Prop :=
  (∃ (s : ℕ → ℕ) (G : (n : ℕ) → (Fin (s n) → Bool) → Fin n → Bool)
    (Sf Gf : List Bool → List Bool), PolyTimeFun Sf ∧ PolyTimeFun Gf ∧
    (∀ n ≥ 2, 1 ≤ s n ∧ s n < n ∧ Sf (List.replicate n true) = Nat.bits (s n) ∧
      ∀ u, Gf (List.replicate n true ++ [false] ++ List.ofFn u) = List.ofFn (G n u)) ∧
    ∀ k : ℕ, ∃ N, ∀ n ≥ max 2 N, ∃ w : (Fin (s n) → Bool) → ℝ,
      (∀ z, 0 ≤ w z) ∧ (∑ z, w z) = 1 ∧
      ∀ C : Circuit, C.Valid n → C.gates.length ≤ n^k →
        let f := fun x : Fin n → Bool => if C.eval (List.ofFn x) then (1:ℝ) else 0
        |∑ z, w z * (f (G n z) - (𝔼 x, f x))| ≤ 1/(n:ℝ)^k) →
  ∃ (s : ℕ → ℕ) (G : (n : ℕ) → (Fin (s n) → Bool) → Fin n → Bool)
    (p : ℕ → ℝ) (Sf Gf : List Bool → List Bool),
    PolyTimeFun Sf ∧ PolyTimeFun Gf ∧
    (∀ n ≥ 2, 1 ≤ s n ∧ s n < n ∧ 0 ≤ p n ∧ p n ≤ 1 ∧
      Sf (List.replicate n true) = Nat.bits (s n) ∧
      ∀ u, Gf (List.replicate n true ++ [false] ++ List.ofFn u) = List.ofFn (G n u)) ∧
    (∀ k : ℕ, ∃ N, ∀ n : ℕ, N ≤ n →
      k * Real.log n ≤ (↑((n-1)/s n : ℕ) : ℝ) * p n) ∧
    ∀ c : ℕ, 1 ≤ c → ∃ N, ∀ n ≥ max 2 N, ∀ C : Circuit, C.Valid n →
      C.gates.length ≤ n ^ c →
      1/2 ≤ frac (fun x : Fin n → Bool => C.eval (List.ofFn x)) →
      p n ≤ frac (fun z => C.eval (List.ofFn (G n z)))

/-- Closure of uniform polynomial time under packing full seed blocks
into fewer than n bits and taking the bitwise XOR of their outputs. -/
def H2 : Prop :=
  ∀ (s : ℕ → ℕ) (G : (n : ℕ) → (Fin (s n) → Bool) → Fin n → Bool)
    (Sf Gf : List Bool → List Bool), PolyTimeFun Sf → PolyTimeFun Gf →
    (∀ n ≥ 2, 1 ≤ s n ∧ s n < n ∧ Sf (List.replicate n true) = Nat.bits (s n) ∧
      ∀ u, Gf (List.replicate n true ++ [false] ++ List.ofFn u) = List.ofFn (G n u)) →
    ∃ Rf Ff : List Bool → List Bool, PolyTimeFun Rf ∧ PolyTimeFun Ff ∧
      ∀ n ≥ 2, let r := (n-1)/s n
               Rf (List.replicate n true) = Nat.bits (r * s n) ∧
               ∀ u : Fin (r * s n) → Bool,
                 Ff (List.replicate n true ++ [false] ++ List.ofFn u) =
                   List.ofFn ((List.ofFn (fun j : Fin r => fun i : Fin (s n) =>
                     u (finProdFinEquiv (j,i)))).foldl (fun (a : Fin n → Bool) z i =>
                     a i ^^ G n z i) (fun _ => false))

/-- Collect a list of signals by extending an existing set of wires. -/
lemma collectSignals {X I : Type} (R : ℕ → Set (X → Bool) → Prop)
    (L : List I) (f : I → X → Bool) (b : ℕ) {m : ℕ} {W : Set (X → Bool)}
    (hw : R m W)
    (make : ∀ i ∈ L, ∀ j V, W ⊆ V → R j V →
      ∃ k U, k ≤ j+b ∧ V ⊆ U ∧ R k U ∧ f i ∈ U) :
    ∃ k U, k ≤ m + L.length*b ∧ W ⊆ U ∧ R k U ∧ ∀ i ∈ L, f i ∈ U := by
  induction L generalizing m W with
  | nil => exact ⟨m, W, by simp, Set.Subset.rfl, hw, by simp⟩
  | cons i L ih =>
    obtain ⟨j,V,hj,hV,hr,hf⟩ := make i (by simp) m W Set.Subset.rfl hw
    obtain ⟨k,U,hk,hU,hs,hg⟩ := ih hr (fun a ha l T hT =>
      make a (List.mem_cons_of_mem _ ha) l T (hV.trans hT))
    refine ⟨k, U, ?_, hV.trans hU, hs, ?_⟩
    · rw [List.length_cons, Nat.add_mul, one_mul]
      omega
    · intro a ha
      rcases List.mem_cons.mp ha with rfl | hl
      · exact hU hf
      · exact hg _ hl

/-- Track all thresholds up to K. Each new input uses two gates per positive threshold,
sharing the previous row. -/
lemma countSignals {X : Type} (R : ℕ → Set (X → Bool) → Prop)
    (step : ∀ m W, R m W → ∀ f ∈ W, ∀ g ∈ W, ∀ o : Bool → Bool → Bool,
      (o = Bool.and ∨ o = Bool.or ∨ o = (fun a _ => !a)) →
      R (m+1) (insert (fun x => o (f x) (g x)) W))
    (K : ℕ) (L : List (X → Bool)) {m : ℕ} {W : Set (X → Bool)} (hw : R m W)
    (constants : ∀ b, (fun _ => b) ∈ W) (hl : ∀ f ∈ L, f ∈ W) :
    ∃ j V, j ≤ m + L.length*(K*2) ∧ R j V ∧ W ⊆ V ∧
      ∀ k : ℕ, k ≤ K → (fun x => decide ((k:ℝ) ≤
        (L.map (fun f => if f x then (1:ℝ) else 0)).sum)) ∈ V := by
  induction L with
  | nil =>
    refine ⟨m, W, by simp, hw, Set.Subset.rfl, ?_⟩
    intro k _
    simpa only [List.map_nil, List.sum_nil] using
      constants (decide ((k:ℝ) ≤ 0))
  | cons f L ih =>
    obtain ⟨j,V,hj,hv,hW,hvK⟩ := ih (fun g h => hl g (List.mem_cons_of_mem _ h))
    let S := fun x => (L.map (fun g => if g x then (1:ℝ) else 0)).sum
    let P := fun (k : ℕ) x => decide ((k:ℝ) ≤ S x)
    let Q := fun (k : ℕ) x => decide ((k:ℝ)+1 ≤ (if f x then (1:ℝ) else 0) + S x)
    have make : ∀ i ∈ List.range K, ∀ t U, V ⊆ U → R t U →
        ∃ u A, u ≤ t+2 ∧ U ⊆ A ∧ R u A ∧ Q i ∈ A := by
      intro i hi t U hU h
      have hi' := List.mem_range.mp hi
      have h1 := step t U h f (hU (hW (hl f (by simp)))) (P i)
        (hU (hvK i (by omega))) Bool.and (Or.inl rfl)
      let g := fun x => f x && P i x
      have h2 := step _ _ h1 g (Set.mem_insert _ _) (P (i+1))
        (Set.mem_insert_of_mem _ (hU (hvK _ hi'))) Bool.or (Or.inr (Or.inl rfl))
      refine ⟨t+2, _, le_rfl, ?_, h2, ?_⟩
      · intro a ha
        exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ ha)
      · have heq : Q i = fun x => g x || P (i+1) x := by
          funext x
          simp only [Q,g,P,Nat.cast_add,Nat.cast_one]
          cases f x
          · simp
          · by_cases hiS : (i:ℝ) ≤ S x
            · simp [hiS, show (i:ℝ)+1 ≤ 1+S x by linarith]
            · simp [hiS, show ¬ (i:ℝ)+1 ≤ 1+S x by linarith,
                show ¬ (i:ℝ)+1 ≤ S x by linarith]
        rw [heq]
        exact Set.mem_insert _ _
    obtain ⟨t,U,ht,hU,hr,hQ⟩ := collectSignals R _ _ _ hv make
    refine ⟨t,U,?_,hr,hW.trans hU,?_⟩
    · rw [List.length_range] at ht
      rw [List.length_cons, Nat.add_mul, one_mul]
      omega
    · intro k hk
      simp only [List.map_cons, List.sum_cons]
      cases k with
      | zero =>
        have hpos (x : X) : 0 ≤ (if f x then (1:ℝ) else 0) + S x := by
          apply add_nonneg (by split <;> norm_num)
          apply List.sum_nonneg
          intro a ha
          obtain ⟨g,_,rfl⟩ := List.mem_map.mp ha
          split <;> norm_num
        change (fun x => decide ((↑(0:ℕ):ℝ) ≤ (if f x then (1:ℝ) else 0) + S x)) ∈ U
        simp only [Nat.cast_zero, hpos, decide_true]
        exact hU (hW (constants true))
      | succ k =>
        simp only [Nat.cast_succ]
        exact hQ k (List.mem_range.mpr hk)

lemma playGates {X : Type} (R : ℕ → Set (X → Bool) → Prop)
    (step : ∀ m W, R m W → ∀ f ∈ W, ∀ g ∈ W, ∀ o : Bool → Bool → Bool,
      (o = Bool.and ∨ o = Bool.or ∨ o = (fun a _ => !a)) →
      R (m+1) (insert (fun x => o (f x) (g x)) W))
    (L : List Gate) (v : X → List Bool) (n : ℕ) (hlen : ∀ x, (v x).length = n)
    {m : ℕ} {W : Set (X → Bool)} (hw : R m W)
    (hf : (fun _ => false) ∈ W)
    (hv : ∀ i : ℕ, (fun x => (v x).getD i false) ∈ W) :
    ∃ U, W ⊆ U ∧ R (m + L.length) U ∧ ∀ i : ℕ, (fun x =>
      (L.foldl (fun w g => w ++ [g.eval w]) (v x)).getD i false) ∈ U := by
  induction L generalizing n m W v with
  | nil => exact ⟨W, Set.Subset.rfl, hw, hv⟩
  | cons g L ih =>
    let U := insert (fun x => g.eval (v x)) W
    have hu : R (m+1) U := by
      cases g with
      | and i j => exact step _ _ hw _ (hv i) _ (hv j) Bool.and (Or.inl rfl)
      | or i j => exact step _ _ hw _ (hv i) _ (hv j) Bool.or (Or.inr (Or.inl rfl))
      | not i => exact step _ _ hw _ (hv i) _ (hv i) (fun a _ => !a) (Or.inr (Or.inr rfl))
    have hW : W ⊆ U := Set.subset_insert _ _
    let v' := fun x => v x ++ [g.eval (v x)]
    have hlen' : ∀ x, (v' x).length = n+1 := by simp [v', hlen]
    have hv' : ∀ i : ℕ, (fun x => (v' x).getD i false) ∈ U := by
      intro i
      rcases lt_trichotomy i n with h|rfl|h
      · have he (x : X) : (v' x).getD i false = (v x).getD i false :=
          List.getD_append _ _ _ _ (by simpa [hlen] using h)
        simp only [he]
        exact hW (hv i)
      · have he (x : X) : (v' x).getD i false = g.eval (v x) := by
          dsimp [v']
          rw [List.getD_append_right _ _ _ _ (le_of_eq (hlen x)), hlen, Nat.sub_self]
          rfl
        simp only [he]
        exact Set.mem_insert _ _
      · have he (x : X) : (v' x).getD i false = false :=
          List.getD_eq_default _ _ (by rw [hlen']; omega)
        simp only [he]
        exact hW hf
    obtain ⟨V,hV,hr,hvV⟩ := ih v' (n+1) hlen' hu (hW hf) hv'
    rw [List.length_cons, show m+(L.length+1) = m+1+L.length by omega]
    exact ⟨V,hW.trans hV,hr,hvV⟩

lemma wireLength (C : Circuit) (x : List Bool) :
    (C.wireValues x).length = x.length + 2 + C.gates.length := by
  have aux (L : List Gate) (v : List Bool) :
      (L.foldl (fun w g => w ++ [g.eval w]) v).length = v.length + L.length := by
    induction L generalizing v with
    | nil => rfl
    | cons g L ih =>
      simp only [List.foldl_cons, ih, List.length_append, List.length_cons, List.length_nil]
      omega
  simp [Circuit.wireValues, aux]

lemma validExtend {n : ℕ} {s : List Gate} (h : (Circuit.mk s 0).Valid n)
    {g : Gate} (hg : ∀ w ∈ g.wires, w < n+2+s.length) :
    (Circuit.mk (s ++ [g]) 0).Valid n := by
  refine ⟨?_, by simp⟩
  intro k w
  change w ∈ (s ++ [g])[k.val].wires → _
  have hk : k.val < (s ++ [g]).length := k.isLt
  by_cases hl : k.val < s.length
  · rw [List.getElem_append_left hl]
    exact h.1 ⟨k.val, hl⟩ w
  · simp only [List.length_append, List.length_singleton] at hk
    have he : k.val = s.length := by omega
    rw [List.getElem_append_right (le_of_not_gt hl)]
    simpa [he] using hg w

/-- Realize the abstract extension rule by appending a gate and preserving every previously
available wire. -/
lemma physicalStep (n : ℕ) :
    let R := fun (m : ℕ) (W : Set ((Fin n → Bool) → Bool)) =>
      ∃ s : List Gate, (Circuit.mk s 0).Valid n ∧ s.length ≤ m ∧
        ∀ f ∈ W, ∃ i, i < n+2+s.length ∧
          ∀ z : Fin n → Bool, (Circuit.mk s i).eval (List.ofFn z) = f z
    ∀ m W, R m W → ∀ f ∈ W, ∀ g ∈ W, ∀ o : Bool → Bool → Bool,
      (o = Bool.and ∨ o = Bool.or ∨ o = (fun a _ => !a)) →
      R (m+1) (insert (fun x => o (f x) (g x)) W) := by
  intro R m W h f hf g hg o ho
  obtain ⟨s,hs,hm,hW⟩ := h
  obtain ⟨i,hi,hfi⟩ := hW f hf
  obtain ⟨j,hj,hgj⟩ := hW g hg
  let v := fun z : Fin n → Bool => (Circuit.mk s 0).wireValues (List.ofFn z)
  have hl (z : Fin n → Bool) : (v z).length = n+2+s.length := by simp [v, wireLength]
  have ex : ∃ a : Gate, (∀ w ∈ a.wires, w < n+2+s.length) ∧
      ∀ z, a.eval (v z) = o (f z) (g z) := by
    change ∀ z, (v z).getD i false = f z at hfi
    change ∀ z, (v z).getD j false = g z at hgj
    rcases ho with rfl | rfl | rfl
    · exact ⟨.and i j, by simp [Gate.wires, hi, hj], by intro z; simp only [Gate.eval, hfi, hgj]⟩
    · exact ⟨.or i j, by simp [Gate.wires, hi, hj], by intro z; simp only [Gate.eval, hfi, hgj]⟩
    · exact ⟨.not i, by simp [Gate.wires, hi], by intro z; simp only [Gate.eval, hfi]⟩
  obtain ⟨a,ha,he⟩ := ex
  have ev (b : ℕ) (z : Fin n → Bool) :
      (Circuit.mk (s ++ [a]) b).eval (List.ofFn z) =
      (v z ++ [a.eval (v z)]).getD b false := by
    simp [Circuit.eval, v, Circuit.wireValues, List.foldl_append]
  refine ⟨s ++ [a], validExtend hs ha, by simp [hm], ?_⟩
  intro q hq
  rcases Set.mem_insert_iff.mp hq with rfl | hq
  · refine ⟨n+2+s.length, by simp, fun z => ?_⟩
    rw [ev, List.getD_append_right _ _ _ _ (le_of_eq (hl z)), hl, Nat.sub_self]
    exact he z
  · obtain ⟨b,hb,hq'⟩ := hW q hq
    refine ⟨b, by simp; omega, fun z => ?_⟩
    rw [ev, List.getD_append _ _ _ _ (by rw [hl]; exact hb)]
    exact hq' z

lemma readInput {n : ℕ} (x : Fin n → Bool) (i : Fin n) :
    (List.ofFn x ++ [false, true]).getD i.val false = x i := by
  have hi : i.val < (List.ofFn x).length := by simp
  rw [List.getD_append _ _ _ _ hi, List.getD_eq_getElem _ _ hi, List.getElem_ofFn]

lemma shiftSignals {n : ℕ} (R : ℕ → Set ((Fin n → Bool) → Bool) → Prop)
    (step : ∀ m W, R m W → ∀ f ∈ W, ∀ g ∈ W, ∀ o : Bool → Bool → Bool,
      (o = Bool.and ∨ o = Bool.or ∨ o = (fun a _ => !a)) →
      R (m+1) (insert (fun x => o (f x) (g x)) W))
    {m : ℕ} {W : Set ((Fin n → Bool) → Bool)} (hw : R m W)
    (constants : ∀ b, (fun _ => b) ∈ W)
    (input : ∀ i : Fin n, (fun z => z i) ∈ W)
    (C : Circuit) (x t : Fin n → Bool) (b : Bool) :
    ∃ j V, j ≤ m+(n+C.gates.length+1) ∧ W ⊆ V ∧ R j V ∧
      (fun z : Fin n → Bool =>
        let v := C.eval (List.ofFn (fun i => x i ^^ z i ^^ t i))
        if b then !v else v) ∈ V := by
  let u := fun (i : Fin n) (z : Fin n → Bool) => x i ^^ z i ^^ t i
  have make : ∀ i ∈ (univ : Finset (Fin n)).toList, ∀ j V, W ⊆ V → R j V →
      ∃ k U, k ≤ j+1 ∧ V ⊆ U ∧ R k U ∧ u i ∈ U := by
    intro i _ j V hV hv
    have h := hV (input i)
    have hop : u i = (fun z => z i) ∨ u i = (fun z => !(z i)) := by
      by_cases hi : x i = t i
      · left
        funext z
        dsimp [u]
        rw [hi]
        cases t i <;> cases z i <;> rfl
      · right
        funext z
        dsimp [u]
        revert hi
        cases x i <;> cases t i <;> cases z i <;> decide
    rcases hop with hq|hq <;> rw [hq]
    · exact ⟨j,V,by omega,Set.Subset.rfl,hv,h⟩
    · exact ⟨j+1,_,le_rfl,Set.subset_insert _ _,step _ _ hv _ h _ h (fun a _ => !a)
        (Or.inr (Or.inr rfl)),Set.mem_insert _ _⟩
  obtain ⟨j,V,hj,hV,hv,hu⟩ := collectSignals R _ u 1 hw make
  simp only [length_toList, card_univ, Fintype.card_fin, mul_one] at hj
  let vs := fun z : Fin n → Bool => List.ofFn (fun i => u i z) ++ [false, true]
  have hvs : ∀ i : ℕ, (fun z => (vs z).getD i false) ∈ V := by
    intro i
    by_cases hi : i < n
    · have he (z) : (vs z).getD i false = u ⟨i,hi⟩ z := readInput _ ⟨i,hi⟩
      simp only [he]
      exact hu _ (by simp)
    · have he (z) : (vs z).getD i false = [false,true].getD (i-n) false := by
        dsimp [vs]
        rw [List.getD_append_right _ _ _ _ (by simp; omega), List.length_ofFn]
      simp only [he]
      exact hV (constants _)
  obtain ⟨U,hU,hr,he⟩ := playGates R step C.gates vs (n+2)
    (by simp [vs]) hv (hV (constants false)) hvs
  have hc := he C.out
  cases b
  · exact ⟨_,U,by omega,hV.trans hU,hr,hc⟩
  · have ht := step _ _ hr _ hc _ hc (fun a _ => !a) (Or.inr (Or.inr rfl))
    exact ⟨_,_,by omega,(hV.trans hU).trans (Set.subset_insert _ _),ht,Set.mem_insert _ _⟩

lemma boundCost {k n a b : ℕ} (hn : 2 ≤ n) (ha : a ≤ n^k) (hb : b ≤ n^k) :
    (a+a)*(n+b+1)+(a+a)*(a*2) ≤ n^(2*k+6) := by
  have hn1 : 1 ≤ n := by omega
  have h0 : 1 ≤ n^k := Nat.one_le_pow _ _ hn1
  let u := n^(k+1)
  have h1 : n ≤ u := by
    dsimp [u]
    rw [pow_succ]
    exact Nat.le_mul_of_pos_left _ h0
  have h2 : n^k ≤ u := Nat.pow_le_pow_right hn1 (Nat.le_succ k)
  calc
    _ ≤ (u+u)*(u+u+u)+(u+u)*(u*2) := by gcongr <;> omega
    _ = 10 * u^2 := by ring
    _ ≤ n^4 * u^2 := Nat.mul_le_mul_right _ (by
      have h := Nat.pow_le_pow_left hn 4
      norm_num at h
      omega)
    _ = _ := by
      dsimp [u]
      rw [← pow_mul, ← pow_add]
      congr 1
      omega

lemma compareSums {n : ℕ} (C : Circuit) (x y : Fin n → Bool) (l : List (Fin n → Bool))
    (z : Fin n → Bool) :
    let f := fun u : Fin n → Bool => if C.eval (List.ofFn u) then (1:ℝ) else 0
    let P := fun (t : Fin n → Bool) (w : Fin n → Bool) =>
      !(C.eval (List.ofFn (fun i => x i ^^ w i ^^ t i)))
    let Q := fun (t : Fin n → Bool) (w : Fin n → Bool) =>
      C.eval (List.ofFn (fun i => y i ^^ w i ^^ t i))
    ((l.map P ++ l.map Q).map (fun g => if g z then (1:ℝ) else 0)).sum =
      (l.length:ℝ) - (l.map (fun t => f (fun i => x i ^^ z i ^^ t i) -
         f (fun i => y i ^^ z i ^^ t i))).sum := by
  intro f P Q
  simp only [List.map_append, List.sum_append]
  induction l with
  | nil => simp
  | cons t l ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_succ]
    have hx : (if P t z then (1:ℝ) else 0) = 1 - f (fun i => x i ^^ z i ^^ t i) := by
      have hbit (b : Bool) : (if !b then (1:ℝ) else 0) = 1 - (if b then 1 else 0) := by
        cases b <;> norm_num
      exact hbit (C.eval (List.ofFn (fun i => x i ^^ z i ^^ t i)))
    have hy : (if Q t z then (1:ℝ) else 0) = f (fun i => y i ^^ z i ^^ t i) := rfl
    linarith only [hx,hy,ih]

/-- A threshold on a list of shifted or complemented test outputs. -/
lemma compileList {n k : ℕ} (hn : 2 ≤ n)
    (L : List ((Fin n → Bool) → Bool)) (t : ℕ)
    (hl : L.length ≤ n^k+n^k) (ht : t ≤ n^k)
    (hsig : ∀ f ∈ L, ∃ (C : Circuit) (x y : Fin n → Bool) (b : Bool),
      C.gates.length ≤ n^k ∧ f = fun z : Fin n → Bool =>
        let v := C.eval (List.ofFn (fun i => x i ^^ z i ^^ y i))
        if b then !v else v) :
    ∃ D : Circuit, D.Valid n ∧ D.gates.length ≤ n^(2*k+6) ∧
      ∀ z : Fin n → Bool, D.eval (List.ofFn z) = true ↔ (t:ℝ) ≤
        (L.map (fun g => if g z then (1:ℝ) else 0)).sum := by
  let R := fun (m : ℕ) (W : Set ((Fin n → Bool) → Bool)) =>
    ∃ s : List Gate, (Circuit.mk s 0).Valid n ∧ s.length ≤ m ∧
      ∀ f ∈ W, ∃ i, i < n+2+s.length ∧
        ∀ z : Fin n → Bool, (Circuit.mk s i).eval (List.ofFn z) = f z
  let W : Set ((Fin n → Bool) → Bool) :=
    {f | (∃ b, f = fun _ => b) ∨ (∃ i : Fin n, f = fun z => z i)}
  have hw : R 0 W := by
    refine ⟨[], by simp [Circuit.Valid], le_rfl, ?_⟩
    intro f hf
    rcases hf with ⟨b,rfl⟩|⟨i,rfl⟩
    · cases b
      · refine ⟨n, by simp, fun z => ?_⟩
        change (List.ofFn z ++ [false,true]).getD n false = false
        rw [List.getD_append_right _ _ _ _ (by simp), List.length_ofFn, Nat.sub_self]
        rfl
      · refine ⟨n+1, by simp, fun z => ?_⟩
        change (List.ofFn z ++ [false,true]).getD (n+1) false = true
        rw [List.getD_append_right _ _ _ _ (by simp), List.length_ofFn, Nat.add_sub_cancel_left]
        rfl
    · exact ⟨i.val, by simp; omega, fun z => readInput z i⟩
  have hmake : ∀ f ∈ L, ∀ j V, W ⊆ V → R j V →
      ∃ u U, u ≤ j+(n+n^k+1) ∧ V ⊆ U ∧ R u U ∧ id f ∈ U := by
    intro f hf j V hV hv
    have hconst (b : Bool) : (fun _ => b) ∈ V := hV (Or.inl ⟨b, rfl⟩)
    have hi (i : Fin n) : (fun z => z i) ∈ V := hV (Or.inr ⟨i, rfl⟩)
    obtain ⟨C,x,y,b,hg,rfl⟩ := hsig f hf
    obtain ⟨u,U,hu,ht',hr,hf'⟩ := shiftSignals R (physicalStep n) hv hconst hi C x y b
    exact ⟨u,U,by omega,ht',hr,hf'⟩
  obtain ⟨j,V,hj,hV,hv,hmem⟩ := collectSignals R L id _ hw hmake
  obtain ⟨u,U,hu,hr,_,hall⟩ := countSignals R (physicalStep n) t L hv
    (fun b => hV (Or.inl ⟨b,rfl⟩)) hmem
  obtain ⟨s,hs,hsu,hU⟩ := hr
  obtain ⟨o,ho,hev⟩ := hU _ (hall t le_rfl)
  refine ⟨⟨s,o⟩, ⟨hs.1,ho⟩, ?_, ?_⟩
  · have hb := boundCost (k := k) hn le_rfl le_rfl
    simp only [zero_add] at hj
    change s.length ≤ n^(2*k+6)
    refine hsu.trans (hu.trans ((Nat.add_le_add hj le_rfl).trans (le_trans ?_ hb)))
    gcongr
  · intro z
    rw [hev z, decide_eq_true_eq]
/-- Compare counts over paired translates by counting failures on the left
and successes on the right. All thresholds up to the list length are shared. -/
lemma compileCounts :
  ∀ k : ℕ, ∃ c : ℕ, 1 ≤ c ∧ ∃ N, ∀ n ≥ max 2 N, ∀ C : Circuit, C.Valid n →
    C.gates.length ≤ n^k → ∀ (x y : Fin n → Bool) (l : List (Fin n → Bool)),
    l.length ≤ n^k → ∃ D : Circuit, D.Valid n ∧ D.gates.length ≤ n^c ∧
    ∀ z : Fin n → Bool,
      let f := fun u : Fin n → Bool => if C.eval (List.ofFn u) then (1:ℝ) else 0
      D.eval (List.ofFn z) = true ↔
        (l.map (fun t => f (fun i => x i ^^ z i ^^ t i) -
          f (fun i => y i ^^ z i ^^ t i))).sum ≤ 0 := by
  intro k
  refine ⟨2*k+6, by omega, 2, ?_⟩
  intro n hn C _ hg x y l hl
  let P := fun (t : Fin n → Bool) (w : Fin n → Bool) =>
    !(C.eval (List.ofFn (fun i => x i ^^ w i ^^ t i)))
  let Q := fun (t : Fin n → Bool) (w : Fin n → Bool) =>
    C.eval (List.ofFn (fun i => y i ^^ w i ^^ t i))
  let L := l.map P ++ l.map Q
  have hL : L.length ≤ n^k+n^k := by
    simp only [L,List.length_append,List.length_map]
    omega
  have hsig : ∀ f ∈ L, ∃ (A : Circuit) (a b : Fin n → Bool) (e : Bool),
      A.gates.length ≤ n^k ∧ f = fun z : Fin n → Bool =>
        let v := A.eval (List.ofFn (fun i => a i ^^ z i ^^ b i))
        if e then !v else v := by
    intro f hf
    rcases List.mem_append.mp hf with h|h
    · obtain ⟨t,_,rfl⟩ := List.mem_map.mp h
      exact ⟨C,x,t,true,hg,rfl⟩
    · obtain ⟨t,_,rfl⟩ := List.mem_map.mp h
      exact ⟨C,y,t,false,hg,rfl⟩
  obtain ⟨D,hv,hs,hD⟩ := compileList (show 2 ≤ n by omega) L _ hL hl hsig
  refine ⟨D,hv,hs,fun z => ?_⟩
  dsimp only
  rw [hD z]
  have he := compareSums C x y l z
  dsimp only at he
  dsimp only [L,P,Q]
  rw [he]
  constructor <;> intro h <;> linarith

lemma frac_as_expect {m : ℕ} (P : (Fin m → Bool) → Bool) :
    frac P = 𝔼 z, (if P z then (1:ℝ) else 0) := by
  rw [Fintype.expect_eq_sum_div_card]
  simp [frac]

/-- Greedily add a translate having nonpositive inner product with the current error. The
mean square of the unnormalized error grows at most linearly. -/
lemma sparseRealization {A B : Type} [Fintype B] [Nonempty B]
    (f : A → B → ℝ) (g : B → ℝ)
    (hb : ∀ a z, (f a z - g z)^2 ≤ 4)
    (hc : ∀ w : B → ℝ, ∃ a, (𝔼 z, w z * f a z) ≤ 𝔼 z, w z * g z)
    (m : ℕ) : ∃ l : List A, l.length = m ∧
      (𝔼 z, ((l.map (fun a => f a z)).sum - (m:ℝ)*g z)^2) ≤ 4*m := by
  induction m with
  | zero => exact ⟨[], rfl, by simp⟩
  | succ m ih =>
    obtain ⟨l, hl, he⟩ := ih
    let w := fun z => (l.map (fun a => f a z)).sum - (m:ℝ)*g z
    obtain ⟨a, ha⟩ := hc w
    refine ⟨a :: l, by simp [hl], ?_⟩
    change (𝔼 z, (w z)^2) ≤ 4*m at he
    calc
      _ ≤ 𝔼 z, ((w z)^2 + 2 * (w z * f a z - w z * g z) + 4) := by
        apply expect_le_expect
        intro z _
        simp only [List.map_cons, List.sum_cons, Nat.cast_succ]
        dsimp [w]
        linarith only [hb a z]
      _ ≤ _ := by
        rw [expect_add_distrib, expect_add_distrib, ← mul_expect, expect_sub_distrib,
          Fintype.expect_const, Nat.cast_succ]
        linarith

/-- An exponential potential for choosing the weights on the seed space. -/
lemma expPayoff (d x : ℝ) (hd : 0 < d) (hd' : d ≤ 1)
    (hx : -1 ≤ x ∧ x ≤ 1) :
    Real.exp (d/16 * (x+d/2)) ≤ 1 + d/16 * (x+d) := by
  let t := d/16 * (x+d/2)
  have ht : -(d/8) ≤ t ∧ t ≤ d/8 := by
    dsimp [t]
    constructor <;> nlinarith
  have h1 : 0 < 1-t := by linarith
  have h2 : t^2 ≤ (d/8)^2 := by nlinarith
  have h3 : Real.exp t * (1-t) ≤ 1 := by
    have h := mul_le_mul_of_nonneg_left (Real.one_sub_le_exp_neg t) (Real.exp_pos t).le
    rwa [Real.exp_neg, mul_inv_cancel₀ (Real.exp_pos t).ne'] at h
  calc
    _ ≤ 1+t+2*t^2 := by
      apply le_of_mul_le_mul_right _ h1
      change Real.exp t * (1-t) ≤ _
      linarith only [h3, mul_nonneg (sq_nonneg t) (show 0 ≤ 1-2*t by linarith)]
    _ ≤ _ := by dsimp [t] at *; linarith only [h2]

lemma mixStep {B : Type} [Fintype B] [Nonempty B] (w f : B → ℝ)
    (hw : ∀ z, 0 < w z) (h : ∀ z, -1 ≤ f z ∧ f z ≤ 1)
    {d : ℝ} (hd : 0 < d) (hd' : d ≤ 1)
    (hf : (∑ z, (w z/(∑ y, w y))*f z) < -d) :
    (∑ z, Real.exp (d/16*(f z+d/2)) * w z) ≤ ∑ z, w z := by
  have hp : 0 < ∑ z, w z := sum_pos (fun z _ => hw z) univ_nonempty
  simp_rw [div_mul_eq_mul_div] at hf
  rw [← sum_div, div_lt_iff₀ hp] at hf
  calc
    _ ≤ ∑ z, (w z + d/16 * (w z*f z + d*w z)) := by
      apply sum_le_sum
      intro z _
      refine (mul_le_mul_of_nonneg_right (expPayoff d (f z) hd hd' (h z)) (hw z).le).trans ?_
      exact le_of_eq (by ring)
    _ ≤ _ := by
      rw [sum_add_distrib, ← mul_sum, sum_add_distrib, ← mul_sum]
      exact add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith))

/-- If every weighting fails, repeatedly add a test on which it fails. The total potential
cannot grow. A seed with cumulative payoff at least minus two would then have more potential
than the entire initial sum. -/
lemma weightsOfListHit {A B : Type} [Fintype B] [Nonempty B]
    (P : A → Prop) (f : A → B → ℝ) (hf : ∀ a z, -1 ≤ f a z ∧ f a z ≤ 1)
    {d : ℝ} (hd : 0 < d) (hd' : d ≤ 1)
    (m : ℕ) (hm : (Fintype.card B : ℝ) < Real.exp (d/16 * (m*(d/2)-2)))
    (hit : ∀ L : List A, L.length = m → (∀ a ∈ L, P a) →
      ∃ z, -2 ≤ (L.map (fun a => f a z)).sum) :
    ∃ w : B → ℝ, (∀ z, 0 ≤ w z) ∧ (∑ z, w z) = 1 ∧
      ∀ a, P a → -d ≤ ∑ z, w z * f a z := by
  by_contra! bad
  let W := fun (L : List A) (z : B) => Real.exp (d/16 *
    ((L.map (fun a => f a z)).sum + L.length*(d/2)))
  have aux (k : ℕ) : ∃ L : List A, L.length = k ∧ (∀ a ∈ L, P a) ∧
      (∑ z, W L z) ≤ Fintype.card B := by
    induction k with
    | zero => exact ⟨[], rfl, by simp, by simp [W]⟩
    | succ k ih =>
      obtain ⟨L,hL,ha,hb⟩ := ih
      have hp (z : B) : 0 < W L z := Real.exp_pos _
      have hs : 0 < ∑ z, W L z := sum_pos (fun z _ => hp z) univ_nonempty
      obtain ⟨a, pa, h⟩ := bad (fun z => W L z / ∑ y, W L y)
        (fun z => div_nonneg (hp z).le hs.le)
        (by rw [← sum_div, div_self hs.ne'])
      refine ⟨a::L, by simp [hL], ?_, ?_⟩
      · intro b hmem
        rcases List.mem_cons.mp hmem with rfl | hb'
        · exact pa
        · exact ha b hb'
      · have he (z : B) : W (a::L) z = Real.exp (d/16*(f a z+d/2)) * W L z := by
          simp only [W, List.map_cons, List.sum_cons, List.length_cons, Nat.cast_succ,
            ← Real.exp_add]
          congr 1
          ring
        simp_rw [he]
        exact (mixStep (W L) (f a) hp (hf a) hd hd' h).trans hb
  obtain ⟨L,hL,ha,hb⟩ := aux m
  obtain ⟨z,hz⟩ := hit L hL ha
  have hsmall := (single_le_sum (f := W L) (fun i _ => (Real.exp_pos _).le)
    (mem_univ z)).trans hb
  have hbig : Real.exp (d/16 * (m*(d/2)-2)) ≤ W L z := by
    dsimp only [W]
    rw [hL, Real.exp_le_exp]
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  exact hm.not_ge (hbig.trans hsmall)

lemma potentialSize {n s : ℕ} (k : ℕ) (hn : 5 ≤ n) (hs : s < n) :
    (Fintype.card (Fin s → Bool) : ℝ) <
      Real.exp ((1/(n:ℝ)^k)/16 * ((↑(n^(2*k+4)) : ℝ)*((1/(n:ℝ)^k)/2)-2)) := by
  have hr : (5:ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0:ℝ) < n := by linarith
  have hp : 1 ≤ (n:ℝ)^k := one_le_pow₀ (by linarith)
  have h4 : (125:ℝ)*n ≤ (n:ℝ)^4 := by
    have h3 : (5:ℝ)^3 ≤ (n:ℝ)^3 := by gcongr
    rw [show 4 = 3+1 by rfl, pow_succ]
    exact mul_le_mul_of_nonneg_right (by norm_num at h3; exact h3) hn0.le
  calc
    _ ≤ Real.exp n := by
      simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
      calc
        (2:ℝ)^s ≤ (2:ℝ)^n := pow_le_pow_right₀ (by norm_num) hs.le
        _ ≤ (Real.exp 1)^n := pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) _
        _ = _ := by rw [← Real.exp_nat_mul, mul_one]
    _ < _ := by
      rw [Real.exp_lt_exp, Nat.cast_pow, pow_add, mul_comm 2 k, pow_mul]
      have he : (1/(n:ℝ)^k)/16 * (((n:ℝ)^k)^2*n^4*((1/(n:ℝ)^k)/2)-2) =
          (n:ℝ)^4/32 - 1/(8*(n:ℝ)^k) := by field_simp; ring
      rw [he]
      linarith [one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 1)
        (show (1:ℝ) ≤ 8*(n:ℝ)^k by linarith)]

lemma listScore {A X : Type} [Fintype X] [Nonempty X]
    (g : A → X → Bool) (L : List A) :
    let V := fun (a : A) (x : X) => if g a x then (1:ℝ) else 0
    let S := fun x => (L.map (fun a => V a x)).sum
    (∀ x, 0 ≤ S x ∧ S x ≤ L.length) ∧
      ∀ x, (L.map (fun a => V a x - (𝔼 y, V a y))).sum = S x - (𝔼 y, S y) := by
  intro V S
  dsimp only [S]
  clear S
  induction L with
  | nil => simp
  | cons a L ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_succ, expect_add_distrib]
    constructor
    · intro x
      have hv : 0 ≤ V a x ∧ V a x ≤ 1 := by dsimp [V]; split <;> norm_num
      constructor <;> linarith [ih.1 x]
    · intro x
      rw [ih.2]
      ring

/-- Use the floor of the mean minus one. Unless the mean is small, a fraction at least one
over the list length reaches this threshold. -/
lemma hitThreshold {n s m : ℕ} (hm : 0 < m)
    (G : (Fin s → Bool) → Fin n → Bool)
    (S : (Fin n → Bool) → ℝ) (hb : ∀ x, 0 ≤ S x ∧ S x ≤ m)
    (hit : ∀ t : ℕ, t ≤ m →
      1/(m:ℝ) ≤ (𝔼 x, if (t:ℝ) ≤ S x then (1:ℝ) else 0) →
      ∃ z, (t:ℝ) ≤ S (G z)) :
    ∃ z, -2 ≤ S (G z) - (𝔼 x, S x) := by
  let a := 𝔼 x, S x
  by_cases ha : a ≤ 2
  · refine ⟨fun _ => false, ?_⟩
    change -2 ≤ _ - a
    linarith [(hb (G (fun _ => false))).1]
  let t := ⌊a-1⌋₊
  have ht : (t:ℝ) ≤ a-1 := Nat.floor_le (by linarith)
  have ham : a ≤ m := expect_le univ_nonempty (fun x _ => (hb x).2)
  have htm : t ≤ m := by exact_mod_cast show (t:ℝ) ≤ m by linarith
  let I := fun x => if (t:ℝ) ≤ S x then (1:ℝ) else 0
  have h : a ≤ (t:ℝ) + m * (𝔼 x, I x) := by
    calc
      _ ≤ 𝔼 x, ((t:ℝ) + m * I x) := by
        apply expect_le_expect
        intro x _
        dsimp [I]
        split <;> linarith [(hb x).2, Nat.cast_nonneg (α := ℝ) t]
      _ = _ := by rw [expect_add_distrib, Fintype.expect_const, mul_expect]
  have hd : 1/(m:ℝ) ≤ (𝔼 x, I x) :=
    (div_le_iff₀ (by positivity : (0:ℝ) < m)).mpr (by linarith)
  obtain ⟨z,hz⟩ := hit t htm hd
  refine ⟨z, ?_⟩
  have hl : a-1 < (t:ℝ)+1 := Nat.lt_floor_add_one _
  change -2 ≤ _ - a
  linarith

/-- The support of a hitting family admits weights approximating all
polynomial-size tests from below. This step requires no sampler for the weights. -/
lemma weightedHit {s : ℕ → ℕ} (G : (n : ℕ) → (Fin (s n) → Bool) → Fin n → Bool)
    (ε : ℕ → ℝ) (hs : ∀ n ≥ 2, s n < n)
    (he : ∀ k : ℕ, ∃ N, ∀ n ≥ N, ε n ≤ 1/(n:ℝ)^k)
    (hh : ∀ c : ℕ, 1 ≤ c → ∃ N, ∀ n ≥ max 2 N, ∀ C : Circuit, C.Valid n →
        C.gates.length ≤ n^c →
        ε n ≤ frac (fun x : Fin n → Bool => C.eval (List.ofFn x)) →
        ∃ z, C.eval (List.ofFn (G n z)) = true) :
    ∀ k : ℕ, ∃ N, ∀ n ≥ max 2 N, ∃ w : (Fin (s n) → Bool) → ℝ,
      (∀ z, 0 ≤ w z) ∧ (∑ z, w z) = 1 ∧
      ∀ C : Circuit, C.Valid n → C.gates.length ≤ n^k →
        let f := fun x : Fin n → Bool => if C.eval (List.ofFn x) then (1:ℝ) else 0
        (-(1/(n:ℝ)^k)) ≤ ∑ z, w z * (f (G n z) - (𝔼 x, f x)) := by
  intro k
  let b := 2*k+4
  obtain ⟨N,hN⟩ := hh (2*b+6) (by omega)
  obtain ⟨M,hM⟩ := he b
  refine ⟨max 5 (max N M), fun n hn => ?_⟩
  have hn5 : 5 ≤ n := by omega
  have hn2 : 2 ≤ n := by omega
  have hnr : (1:ℝ) ≤ n := by exact_mod_cast show 1 ≤ n by omega
  let g := fun (C : Circuit) (x : Fin n → Bool) => C.eval (List.ofFn x)
  let V := fun C x => if g C x then (1:ℝ) else 0
  let f := fun C z => V C (G n z) - (𝔼 x, V C x)
  let P := fun C : Circuit => C.Valid n ∧ C.gates.length ≤ n^k
  have hf (C : Circuit) (z) : -1 ≤ f C z ∧ f C z ≤ 1 := by
    have hv (x) : 0 ≤ V C x ∧ V C x ≤ 1 := by dsimp [V]; split <;> norm_num
    have hu := expect_le univ_nonempty (fun x _ => (hv x).2)
    have hl := expect_nonneg (s := univ) (fun x _ => (hv x).1)
    dsimp only [f]
    constructor <;> linarith [hv (G n z)]
  have hd : 0 < 1/(n:ℝ)^k := by positivity
  have hd' : 1/(n:ℝ)^k ≤ 1 := div_le_self (by norm_num) (one_le_pow₀ hnr)
  suffices hit : ∀ L : List Circuit, L.length = n^b → (∀ C ∈ L, P C) →
      ∃ z, -2 ≤ (L.map (fun C => f C z)).sum by
    obtain ⟨w,hw,hw1,hwt⟩ := weightsOfListHit P f hf hd hd' (n^b)
      (potentialSize k hn5 (hs n hn2)) hit
    exact ⟨w,hw,hw1,fun C hv hc => hwt C ⟨hv,hc⟩⟩
  intro L hl hp
  let S := fun x => (L.map (fun C => V C x)).sum
  obtain ⟨hb,ha⟩ := listScore g L
  have hu : ∀ x, 0 ≤ S x ∧ S x ≤ (↑(n^b) : ℝ) := by rw [← hl]; exact hb
  suffices ht : ∃ z, -2 ≤ S (G n z) - (𝔼 x, S x) by
    obtain ⟨z,hz⟩ := ht
    exact ⟨z, hz.trans (ha (G n z)).ge⟩
  apply hitThreshold (by positivity : 0 < n^b) (G n) S hu
  intro t ht hprob
  have hlen : (L.map g).length ≤ n^b+n^b := by rw [List.length_map,hl]; omega
  have hsig : ∀ f' ∈ L.map g, ∃ (C : Circuit) (x y : Fin n → Bool) (v : Bool),
      C.gates.length ≤ n^b ∧ f' = fun z : Fin n → Bool =>
        let w := C.eval (List.ofFn (fun i => x i ^^ z i ^^ y i))
        if v then !w else w := by
    intro f' hf'
    obtain ⟨C,hC,rfl⟩ := List.mem_map.mp hf'
    refine ⟨C,fun _ => false,fun _ => false,false,
      (hp C hC).2.trans (Nat.pow_le_pow_right (by omega) (by dsimp [b]; omega)), ?_⟩
    funext z
    simp [g]
  obtain ⟨D,hv,hsz,hD⟩ := compileList hn2 (L.map g) t hlen ht hsig
  have hev (z : Fin n → Bool) : D.eval (List.ofFn z) = true ↔ (t:ℝ) ≤ S z := by
    rw [hD, List.map_map]
    rfl
  have hprob' : ε n ≤ frac (fun x : Fin n → Bool => D.eval (List.ofFn x)) := by
    rw [frac_as_expect]
    simp only [hev]
    rw [Nat.cast_pow] at hprob
    exact (hM n (by omega)).trans hprob
  obtain ⟨z,hz⟩ := hN n (by omega) D hv hsz hprob'
  exact ⟨z, (hev _).mp hz⟩

lemma complementTest {n : ℕ} (C : Circuit) (hv : C.Valid n) :
    ∃ D : Circuit, D.Valid n ∧ D.gates.length = C.gates.length + 1 ∧
      ∀ z : Fin n → Bool, D.eval (List.ofFn z) = !C.eval (List.ofFn z) := by
  let a := Gate.not C.out
  let w := n+2+C.gates.length
  have hg : ∀ i ∈ a.wires, i < n+2+C.gates.length := by simp [a,Gate.wires,hv.2]
  have h0 : (Circuit.mk C.gates 0).Valid n := ⟨hv.1, by simp⟩
  have h' := validExtend h0 hg
  refine ⟨⟨C.gates ++ [a],w⟩, ⟨h'.1, by simp [w]⟩, by simp, ?_⟩
  intro z
  let v := C.wireValues (List.ofFn z)
  have hl : v.length = w := by simp [v, w, wireLength]
  have he : (Circuit.mk (C.gates ++ [a]) w).eval (List.ofFn z) =
      (v ++ [a.eval v]).getD w false := by
    simp [Circuit.eval, Circuit.wireValues, v, List.foldl_append]
  rw [he, List.getD_append_right _ _ _ _ hl.le, hl, Nat.sub_self]
  rfl

lemma twoSided {n m k : ℕ} (hn : 2 ≤ n)
    (G : (Fin m → Bool) → Fin n → Bool) (w : (Fin m → Bool) → ℝ)
    (h : ∀ C : Circuit, C.Valid n → C.gates.length ≤ n^(k+1) →
      let f := fun x : Fin n → Bool => if C.eval (List.ofFn x) then (1:ℝ) else 0
      (-(1/(n:ℝ)^(k+1))) ≤ ∑ z, w z * (f (G z) - (𝔼 x, f x))) :
    ∀ C : Circuit, C.Valid n → C.gates.length ≤ n^k →
      let f := fun x : Fin n → Bool => if C.eval (List.ofFn x) then (1:ℝ) else 0
      |∑ z, w z * (f (G z) - (𝔼 x, f x))| ≤ 1/(n:ℝ)^k := by
  intro C hv hs f
  obtain ⟨D,hd,hl,he⟩ := complementTest C hv
  have hm : n^k+1 ≤ n^(k+1) := by
    rw [pow_succ]
    have hp : 1 ≤ n^k := Nat.one_le_pow _ _ (by omega)
    nlinarith
  have hc := h C hv (by omega)
  have hd' := h D hd (by omega)
  have hx (x : Fin n → Bool) :
      (if D.eval (List.ofFn x) then (1:ℝ) else 0) = 1 - f x := by
    rw [he]
    have hb (b : Bool) : (if !b then (1:ℝ) else 0) = 1 - (if b then 1 else 0) := by
      cases b <;> norm_num
    exact hb _
  dsimp only at hd'
  simp only [hx, expect_sub_distrib, Fintype.expect_const, sub_sub_sub_cancel_left] at hd'
  have hnr : (1:ℝ) ≤ n := by exact_mod_cast show 1 ≤ n by omega
  have hle := one_div_le_one_div_of_le (by positivity : (0:ℝ) < (n:ℝ)^k)
    (pow_le_pow_right₀ hnr (Nat.le_succ k))
  apply abs_le.mpr
  refine ⟨(neg_le_neg hle).trans hc, ?_⟩
  have hneg : (∑ z, w z * ((𝔼 x, f x) - f (G z))) =
      -(∑ z, w z * (f (G z) - (𝔼 x, f x))) := by
    rw [← sum_neg_distrib]
    apply sum_congr rfl
    intro z _
    ring
  rw [hneg] at hd'
  exact (le_of_neg_le_neg hd').trans hle

/-- On the event that the short list has nonpositive score, the approximation error bounds
the positive gap. Use Cauchy-Schwarz on the error and the old range bound elsewhere. -/
lemma shrinkBound {B : Type} [Fintype B] [Nonempty B] (v g : B → ℝ)
    {R A p₀ : ℝ} (hA : 0 < A) (hR : 0 ≤ R) (hg : ∀ z, g z ≤ R)
    (he : (𝔼 z, (v z - A^2*g z)^2) ≤ 4*A^2)
    (hp : p₀ ≤ 𝔼 z, (if v z ≤ 0 then (1:ℝ) else 0)) :
    (𝔼 z, g z) ≤ (1-p₀)*R + 2/A := by
  let e := fun z => |v z - A^2*g z|
  let p := fun z => if v z ≤ 0 then (1:ℝ) else 0
  change p₀ ≤ 𝔼 z, p z at hp
  have he' : (𝔼 z, e z) ≤ 2*A := by
    have cs := expect_mul_sq_le_sq_mul_sq univ (fun _ : B => (1:ℝ)) e
    simp only [e, one_mul, one_pow, Fintype.expect_const, sq_abs] at cs
    dsimp [e]
    nlinarith
  have h : A^2 * (𝔼 z, g z) ≤ A^2*R - A^2*R * (𝔼 z, p z) + (𝔼 z, e z) := by
    calc
      _ = 𝔼 z, A^2 * g z := mul_expect _ _ _
      _ ≤ 𝔼 z, (A^2*R - A^2*R*p z + e z) := by
        apply expect_le_expect
        intro z _
        dsimp [p, e]
        split
        · linarith only [neg_le_abs (v z - A^2*g z), ‹v z ≤ 0›]
        · linarith only [mul_le_mul_of_nonneg_left (hg z) (sq_nonneg A),
            abs_nonneg (v z - A^2*g z)]
      _ = _ := by rw [expect_add_distrib, expect_sub_distrib, Fintype.expect_const, mul_expect]
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hA)
  have hc : A^2*(2/A) = 2*A := by field_simp
  linarith only [h, hc, he', mul_le_mul_of_nonneg_left hp (show 0 ≤ A^2*R by positivity)]

lemma iterChoice {X B : Type} [Fintype B] [Nonempty B]
    (op : X → X → X) (zero : X) (hz : ∀ x, op x zero = x)
    (ha : ∀ x a b, op (op x a) b = op x (op a b))
    (S : B → X) (f : X → ℝ) (u v : B → X) (w : B → ℝ) (j : ℕ) :
    let T := fun (q : X → ℝ) (x : X) => 𝔼 z, q (op x (S z))
    ∃ t, (𝔼 z, w z * (f (op (u z) t) - f (op (v z) t))) ≤
      𝔼 z, w z * (T^[j] f (u z) - T^[j] f (v z)) := by
  intro T
  induction j generalizing u v with
  | zero => exact ⟨zero, by simp [hz]⟩
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    have step (z : B) : w z * (T (T^[j] f) (u z) - T (T^[j] f) (v z)) =
        𝔼 b, w z * (T^[j] f (op (u z) (S b)) - T^[j] f (op (v z) (S b))) := by
      rw [← mul_expect, expect_sub_distrib]
    simp_rw [step]
    rw [expect_comm]
    obtain ⟨b, _, hb⟩ := exists_le_of_expect_le univ_nonempty (le_refl
      (𝔼 b, 𝔼 z, w z * (T^[j] f (op (u z) (S b)) - T^[j] f (op (v z) (S b)))))
    obtain ⟨t, ht⟩ := ih (fun z => op (u z) (S b)) (fun z => op (v z) (S b))
    refine ⟨op (S b) t, ?_⟩
    simpa only [ha] using ht.trans hb

/-- After j independent blocks the range is at most the geometric term plus j times the one-
step sampling error. -/
lemma iterateRange {X B : Type} [Fintype B] [Nonempty B]
    (op : X → X → X) (zero : X) (hz : ∀ x, op x zero = x)
    (ha : ∀ x a b, op (op x a) b = op x (op a b))
    (S : B → X) (f : X → ℝ) (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (a : ℕ) (apos : 0 < a) (p : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hit : ∀ x y (l : List X), l.length = a^2 →
      p ≤ 𝔼 z, (if (l.map (fun t =>
        f (op (op x (S z)) t) - f (op (op y (S z)) t))).sum ≤ 0 then (1:ℝ) else 0))
    (j : ℕ) :
    let T := fun (q : X → ℝ) (x : X) => 𝔼 z, q (op x (S z))
    ∀ x y, T^[j] f x - T^[j] f y ≤ (1-p)^j + j*(2/a) := by
  intro T
  have hnp : 0 ≤ 1-p := by linarith
  have unit (k : ℕ) (x : X) : 0 ≤ T^[k] f x ∧ T^[k] f x ≤ 1 := by
    induction k generalizing x with
    | zero => exact hf x
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact ⟨expect_nonneg fun z _ => (ih _).1, expect_le univ_nonempty fun z _ => (ih _).2⟩
  induction j with
  | zero =>
    intro x y
    simp only [Function.iterate_zero_apply, pow_zero, Nat.cast_zero, zero_mul, add_zero]
    linarith [(hf x).2, (hf y).1]
  | succ j ih =>
    intro x y
    let u := fun z => op x (S z)
    let v := fun z => op y (S z)
    let F := fun t z => f (op (u z) t) - f (op (v z) t)
    let g := fun z => T^[j] f (u z) - T^[j] f (v z)
    have hb (t : X) (z : B) : (F t z - g z)^2 ≤ 4 := by
      have hu := unit j (u z)
      have hv := unit j (v z)
      have hx := hf (op (u z) t)
      have hy := hf (op (v z) t)
      have hh : |F t z - g z| ≤ 2 := by
        dsimp [F, g]
        rw [abs_le]
        constructor <;> linarith
      nlinarith [sq_abs (F t z - g z), abs_nonneg (F t z - g z)]
    obtain ⟨l, hl, he⟩ := sparseRealization F g hb (fun w =>
      iterChoice op zero hz ha S f u v w j) (a^2)
    rw [Nat.cast_pow] at he
    have h := shrinkBound (fun z => (l.map (fun t => F t z)).sum) g
      (by exact_mod_cast apos : (0:ℝ) < a)
      (by positivity : (0:ℝ) ≤ (1-p)^j + j*(2/a)) (fun z => ih (u z) (v z)) he (hit x y l hl)
    rw [Function.iterate_succ_apply']
    change (𝔼 z, T^[j] f (u z)) - (𝔼 z, T^[j] f (v z)) ≤ _
    rw [← expect_sub_distrib, pow_succ]
    change (𝔼 z, g z) ≤ _
    rw [Nat.cast_succ]
    linarith only [h, show 0 ≤ p * (j:ℝ) * (2/a) by positivity]

lemma iterMean {X B : Type} [Fintype X] [Nonempty X] [Fintype B] [Nonempty B]
    (op : X → X → X) (hinv : ∀ s x, op (op x s) s = x) (S : B → X) (f : X → ℝ)
    (j : ℕ) (x : X) (R : ℝ)
    (hb : ∀ u v, let T := fun (q : X → ℝ) (y : X) => 𝔼 z, q (op y (S z))
                 T^[j] f u - T^[j] f v ≤ R) :
    let T := fun (q : X → ℝ) (y : X) => 𝔼 z, q (op y (S z))
    |T^[j] f x - (𝔼 y, f y)| ≤ R := by
  intro T
  change ∀ u v, T^[j] f u - T^[j] f v ≤ R at hb
  have hm (k : ℕ) : (𝔼 y, T^[k] f y) = 𝔼 y, f y := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      change (𝔼 y, 𝔼 z, T^[k] f (op y (S z))) = _
      rw [expect_comm, ← ih, ← Fintype.expect_const (ι := B) (𝔼 y, T^[k] f y)]
      apply expect_congr rfl
      intro z _
      exact Fintype.expect_equiv (Function.Involutive.toPerm (fun y => op y (S z))
        (hinv (S z))) _ _ (fun _ => rfl)
  rw [← hm j, abs_le]
  constructor
  · have h := expect_le (univ_nonempty (α := X)) (fun y _ => hb y x)
    rw [expect_sub_distrib, Fintype.expect_const] at h
    linarith
  · have h := expect_le (univ_nonempty (α := X)) (fun y _ => hb x y)
    rw [expect_sub_distrib, Fintype.expect_const] at h
    exact h

lemma decay {n r : ℕ} {p : ℝ} (k : ℕ) (hn : 3 ≤ n) (hr : r ≤ n)
    (hp : p ≤ 1) (hg : (↑(k+1 : ℕ):ℝ) * Real.log n ≤ r*p) :
    (1-p)^r + r*(2/(↑(n^(k+2)) : ℝ)) ≤ 1/(n:ℝ)^k := by
  have hn0 : (0:ℝ) < n := by exact_mod_cast show 0 < n by omega
  have hdec : (1-p)^r ≤ 1/(n:ℝ)^(k+1) := by
    calc
      _ ≤ (Real.exp (-p))^r :=
        pow_le_pow_left₀ (sub_nonneg.mpr hp) (by linarith [Real.add_one_le_exp (-p)]) _
      _ = Real.exp (r*(-p)) := (Real.exp_nat_mul _ _).symm
      _ ≤ Real.exp (-Real.log ((n:ℝ)^(k+1))) := by
        rw [Real.exp_le_exp, Real.log_pow]
        linarith
      _ = _ := by rw [Real.exp_neg, Real.exp_log (by positivity), one_div]
  have hnr : (3:ℝ) ≤ n := by exact_mod_cast hn
  have hrr : (r:ℝ) ≤ n := by exact_mod_cast hr
  calc
    _ ≤ 1/(n:ℝ)^(k+1) + n*(2/(↑(n^(k+2)) : ℝ)) :=
      add_le_add hdec (mul_le_mul_of_nonneg_right hrr (by positivity))
    _ ≤ _ := by
      rw [Nat.cast_pow, pow_succ, pow_succ]
      field_simp
      simp only [pow_succ]
      linarith only [mul_le_mul_of_nonneg_right hnr (by positivity : (0:ℝ) ≤ (n:ℝ)^k*n)]

/-- Choose the largest exponent up to n whose threshold has passed. No monotonicity of the
individual thresholds is needed. -/
lemma commonError (d : ℕ → Circuit → ℝ)
    (hd : ∀ k : ℕ, ∃ N, ∀ n : ℕ, N ≤ n → ∀ C : Circuit,
      C.Valid n → C.gates.length ≤ n^k → d n C ≤ 1/(n:ℝ)^k) :
    ∃ ε : ℕ → ℝ, (∀ n ≥ 2, 0 < ε n ∧ ε n ≤ 1) ∧
      (∀ k : ℕ, ∃ N, ∀ n ≥ N, ε n ≤ 1/(n:ℝ)^k) ∧
      ∀ c : ℕ, 1 ≤ c → ∃ N, ∀ n ≥ max 2 N, ∀ C : Circuit, C.Valid n →
        C.gates.length ≤ n^c → d n C ≤ ε n := by
  choose N hN using hd
  let r (n : ℕ) := Nat.findGreatest (fun k => N k ≤ n) n
  have hr (k n : ℕ) (h : max k (N k) ≤ n) : k ≤ r n ∧ N (r n) ≤ n := by
    have h1 := (max_le_iff.mp h).1
    have h2 := (max_le_iff.mp h).2
    exact ⟨Nat.le_findGreatest h1 h2, Nat.findGreatest_spec (P := fun k => N k ≤ n) h1 h2⟩
  refine ⟨fun n => 1/(n:ℝ)^(r n), ?_, ?_, ?_⟩
  · intro n hn
    have h1 : (1:ℝ) ≤ n := by exact_mod_cast show 1 ≤ n by omega
    exact ⟨by positivity, div_le_self (by norm_num) (one_le_pow₀ h1)⟩
  · intro k
    refine ⟨max 2 (max k (N k)), fun n hn => ?_⟩
    have h1 : (1:ℝ) ≤ n := by exact_mod_cast show 1 ≤ n by omega
    exact one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_right₀ h1 (hr k n (by omega)).1)
  · intro c _
    refine ⟨max c (N c), fun n hn C hv hs => ?_⟩
    obtain ⟨h1,h2⟩ := hr c n (by omega)
    exact hN _ _ h2 C hv (hs.trans (Nat.pow_le_pow_right (by omega) h1))

lemma halfBySwap {X : Type} [Fintype X] [Nonempty X]
    (swap : X → X) (hi : Function.Involutive swap)
    (d : X → ℝ) (hd : ∀ x, d (swap x) = -d x) :
    1/2 ≤ 𝔼 z, (if d z ≤ 0 then (1:ℝ) else 0) := by
  let I := fun z => if d z ≤ 0 then (1:ℝ) else 0
  have hs : (𝔼 z, I (swap z)) = (𝔼 z, I z) :=
    Fintype.expect_equiv (Function.Involutive.toPerm swap hi) _ _ (fun _ => rfl)
  have h : (1:ℝ) ≤ 𝔼 z, (I z + I (swap z)) := by
    apply le_expect univ_nonempty
    intro z _
    simp only [I, hd]
    split_ifs <;> linarith
  rw [expect_add_distrib, hs] at h
  change (1:ℝ)/2 ≤ 𝔼 z, I z
  linarith

/-- Translation by the XOR of x and y interchanges the two scores. Ties are accepted on both
sides. -/
lemma cmpDense {n : ℕ} (f : (Fin n → Bool) → ℝ) (x y : Fin n → Bool)
    (l : List (Fin n → Bool)) :
    let d := fun z : Fin n → Bool => (l.map (fun t =>
      f (fun i => x i ^^ z i ^^ t i) - f (fun i => y i ^^ z i ^^ t i))).sum
    1/2 ≤ 𝔼 z, (if d z ≤ 0 then (1:ℝ) else 0) := by
  intro d
  let swap := fun (z : Fin n → Bool) i => x i ^^ y i ^^ z i
  have hi : Function.Involutive swap := by
    intro z
    funext i
    dsimp [swap]
    cases x i <;> cases y i <;> cases z i <;> rfl
  apply halfBySwap swap hi d
  intro z
  have hx (i : Fin n) : (x i ^^ swap z i) = (y i ^^ z i) := by
    dsimp [swap]
    cases x i <;> cases y i <;> cases z i <;> rfl
  have hy (i : Fin n) : (y i ^^ swap z i) = (x i ^^ z i) := by
    dsimp [swap]
    cases x i <;> cases y i <;> cases z i <;> rfl
  dsimp [d]
  simp only [hx, hy]
  clear d
  induction l with
  | nil => simp
  | cons t l ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [ih]
    ring

lemma blockLaw {X B : Type} [Fintype B] [Nonempty B] (op : X → X → X)
    (S : B → X) (f : X → ℝ) (r : ℕ) (x : X) :
    let T := fun (q : X → ℝ) (y : X) => 𝔼 z, q (op y (S z))
    (𝔼 u : Fin r → B, f ((List.ofFn u).foldl (fun a z => op a (S z)) x)) = T^[r] f x := by
  intro T
  induction r generalizing x with
  | zero => simp
  | succ r ih =>
    let e : B × (Fin r → B) ≃ (Fin (r+1) → B) := Fin.consEquiv (fun _ => B)
    let g := fun (u : Fin (r+1) → B) => f ((List.ofFn u).foldl (fun a z => op a (S z)) x)
    have h := Fintype.expect_equiv e (fun u => g (e u)) g (fun _ => rfl)
    change (𝔼 u, g u) = _
    rw [← h, ← univ_product_univ, expect_product, Function.iterate_succ_apply']
    apply expect_congr rfl
    intro z _
    have hc (v : Fin r → B) : List.ofFn (e (z,v)) = z :: List.ofFn v := by
      change List.ofFn (Fin.cons (α := fun _ => B) z v) = _
      rw [List.ofFn_succ]
      simp
    simp only [g, hc, List.foldl_cons]
    exact ih _

/-- Reindex one uniform seed by independent full blocks before folding their outputs. -/
lemma flatBlockLaw {m n : ℕ} (G : (Fin m → Bool) → Fin n → Bool)
    (f : (Fin n → Bool) → ℝ) (r : ℕ) :
    let T := fun (q : (Fin n → Bool) → ℝ) (x : Fin n → Bool) =>
      𝔼 z, q (fun i => x i ^^ G z i)
    (𝔼 u : Fin (r*m) → Bool, f ((List.ofFn (fun j : Fin r => fun i : Fin m =>
      u (finProdFinEquiv (j,i)))).foldl (fun (a : Fin n → Bool) z i =>
      a i ^^ G z i) (fun _ => false))) = T^[r] f (fun _ => false) := by
  intro T
  let e : (Fin (r*m) → Bool) ≃ (Fin r → Fin m → Bool) :=
    (Equiv.arrowCongr finProdFinEquiv.symm (Equiv.refl Bool)).trans
      (Equiv.curry (Fin r) (Fin m) Bool)
  have h := blockLaw (fun (x y : Fin n → Bool) i => x i ^^ y i) G f r (fun _ => false)
  refine Eq.trans ?_ h
  exact Fintype.expect_equiv e _ _ (fun _ => rfl)

lemma eventBridge {n : ℕ} (D : Circuit) (d : (Fin n → Bool) → ℝ)
    (hD : ∀ z : Fin n → Bool, D.eval (List.ofFn z) = true ↔ d z ≤ 0)
    {m : ℕ} (G : (Fin m → Bool) → Fin n → Bool) :
    frac (fun z => D.eval (List.ofFn (G z))) =
    𝔼 z, (if d (G z) ≤ 0 then (1:ℝ) else 0) := by
  rw [frac_as_expect]
  simp only [hD]

theorem main : H1 → H2 → type_of% @OMA.S_prg_from_hsg.main := by
  intro hw hu h
  obtain ⟨s, G, p, Sf, Gf, hS, hG, hform, hg, hwk⟩ := hw (by
    obtain ⟨t,H,ε,Tf,Hf,hT,hH,hfmt,hε,hh⟩ := h
    refine ⟨t,H,Tf,Hf,hT,hH,?_,?_⟩
    · intro n hn
      obtain ⟨h1,h2,_,_,h3,h4⟩ := hfmt n hn
      exact ⟨h1,h2,h3,h4⟩
    · intro k
      obtain ⟨N,hN⟩ := weightedHit H ε (fun n hn => (hfmt n hn).2.1) hε hh (k+1)
      refine ⟨N,fun n hn => ?_⟩
      obtain ⟨w,hw0,hw1,hw'⟩ := hN n hn
      exact ⟨w,hw0,hw1,twoSided (by omega : 2 ≤ n) (H n) w hw'⟩)
  obtain ⟨Rf, Ff, hR, hF, hpack⟩ := hu s G Sf Gf hS hG (by
    intro n hn
    obtain ⟨h1,h2,_,_,h3,h4⟩ := hform n hn
    exact ⟨h1,h2,h3,h4⟩)
  let r := fun n => (n-1)/s n
  let F := fun (n : ℕ) (u : Fin (r n * s n) → Bool) =>
    (List.ofFn (fun j : Fin (r n) => fun i : Fin (s n) =>
      u (finProdFinEquiv (j,i)))).foldl (fun (a : Fin n → Bool) z i =>
      a i ^^ G n z i) (fun _ => false)
  let d := fun (n : ℕ) (C : Circuit) =>
    |frac (fun z => C.eval (List.ofFn (F n z))) -
      frac (fun x : Fin n → Bool => C.eval (List.ofFn x))|
  suffices hd : ∀ k : ℕ, ∃ N, ∀ n : ℕ, N ≤ n → ∀ C : Circuit,
      C.Valid n → C.gates.length ≤ n^k → d n C ≤ 1/(n:ℝ)^k by
    obtain ⟨ε, he, hneg, hsec⟩ := commonError d hd
    refine ⟨fun n => r n * s n, F, ε, Rf, Ff, hR, hF, ?_, hneg, hsec⟩
    intro n hn
    obtain ⟨hs, hsn, _⟩ := hform n hn
    have hr : 0 < r n := Nat.div_pos (by omega) hs
    exact ⟨Nat.mul_pos hr hs, lt_of_le_of_lt (Nat.div_mul_le_self (n-1) (s n)) (by omega),
      (he n hn).1, (he n hn).2, hpack n hn⟩
  intro k
  obtain ⟨c,hc1,N,hN⟩ := compileCounts ((k+2)*2)
  obtain ⟨M,hM⟩ := hwk c hc1
  obtain ⟨K,hK⟩ := hg (k+1)
  refine ⟨max 3 (max N (max M K)), fun n hn C hv hs => ?_⟩
  have hn3 : 3 ≤ n := by omega
  have hn1 : 0 < n := by omega
  have hsize := hs.trans (Nat.pow_le_pow_right hn1 (show k ≤ (k+2)*2 by omega))
  obtain ⟨_,_,hp,hp',_⟩ := hform n (by omega)
  let f := fun u : Fin n → Bool => if C.eval (List.ofFn u) then (1:ℝ) else 0
  let op := fun (x y : Fin n → Bool) i => x i ^^ y i
  have hr : r n ≤ n := (Nat.div_le_self _ _).trans (Nat.sub_le _ _)
  have hbound := decay k hn3 hr hp' (hK n (by omega))
  have hzero : ∀ x, op x (fun _ => false) = x := by intro x; funext i; simp [op]
  have ha : ∀ x a b, op (op x a) b = op x (op a b) := by
    intro x a b; funext i; exact Bool.xor_assoc _ _ _
  have hinv : ∀ s x, op (op x s) s = x := by
    intro s x; funext i; simp [op]
  have hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1 := by intro x; dsimp [f]; split <;> norm_num
  change |frac (fun z => C.eval (List.ofFn (F n z))) -
    frac (fun x : Fin n → Bool => C.eval (List.ofFn x))| ≤ _
  rw [frac_as_expect, frac_as_expect]
  change |(𝔼 z, f (F n z)) - (𝔼 x, f x)| ≤ _
  have hflat : (𝔼 z, f (F n z)) = _ := flatBlockLaw (G n) f (r n)
  rw [hflat]
  refine le_trans (iterMean op hinv (G n) f (r n) (fun _ => false) _ ?_) hbound
  apply iterateRange op (fun _ => false) hzero ha (G n) f hf (n^(k+2))
    (by positivity) (p n) hp hp'
  intro x y l hl
  obtain ⟨D,hdv,hds,hDe⟩ := hN n (by omega) C hv hsize x y l (by rw [hl, pow_mul])
  let q := fun z : Fin n → Bool => (l.map (fun t =>
    f (op (op x z) t) - f (op (op y z) t))).sum
  have hd := eventBridge D q hDe (m := n) id
  have ht := hM n (by omega) D hdv hds ((cmpDense f x y l).trans hd.ge)
  exact ht.trans_eq (eventBridge D q hDe (G n))

end OMA.R_prg_from_hsg_R1
