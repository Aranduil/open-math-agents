import OMAStatements.S_oeis_a214945

-- Combine the squarefree test for A214945 with the polynomial
-- evaluation by fresh letters used for A215229.
open Finset PowerSeries OMA.S_oeis_a214945

section engine

variable (q : List ℕ → Bool)

/-- Completions of `u` by `r` letters below `N` that pass the test `q`. -/
def H (N : ℕ) (u : List ℕ) (r : ℕ) : ℕ :=
  ∑ v : Fin r → Fin N, if q (u ++ List.ofFn fun i => (v i : ℕ)) then 1 else 0

lemma H_zero (N : ℕ) (u : List ℕ) : H q N u 0 = if q u then 1 else 0 := by
  simp [H]

lemma H_succ (N : ℕ) (u : List ℕ) (r : ℕ) :
    H q N u (r + 1) = ∑ x : Fin N, H q N (u ++ [(x : ℕ)]) r := by
  unfold H
  rw [← (Fin.consEquiv fun _ => Fin N).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun v _ => ?_
  simp [Fin.consEquiv, List.ofFn_succ]

lemma swap_fin_val {N : ℕ} (x y : Fin N) (i : Fin N) :
    ((Equiv.swap x y i : Fin N) : ℕ) = Equiv.swap (x : ℕ) (y : ℕ) (i : ℕ) := by
  simp only [Equiv.swap_apply_def, Fin.ext_iff]
  split_ifs <;> rfl

lemma H_swap (hq : ∀ f : ℕ → ℕ, f.Injective → ∀ l, q (l.map f) = q l) (N : ℕ) (u : List ℕ)
    (r : ℕ) (x y : ℕ) (hx : x < N) (hy : y < N) :
    H q N (u.map (Equiv.swap x y)) r = H q N u r := by
  unfold H
  let σ : Equiv.Perm (Fin N) := Equiv.swap ⟨x, hx⟩ ⟨y, hy⟩
  rw [← (Equiv.arrowCongr (Equiv.refl (Fin r)) σ).sum_comp]
  refine Finset.sum_congr rfl fun v _ => ?_
  congr 1
  rw [← hq (Equiv.swap x y) (Equiv.injective _) (u ++ _)]
  simp only [List.map_append, List.map_ofFn]
  simp [Function.comp_def,σ,swap_fin_val]

lemma H_fresh (hq : ∀ f : ℕ → ℕ, f.Injective → ∀ l, q (l.map f) = q l) (N : ℕ) (u : List ℕ)
    (r d x : ℕ) (hu : ∀ c ∈ u, c < d) (hdx : d ≤ x) (hx : x < N) :
    H q N (u ++ [x]) r = H q N (u ++ [d]) r := by
  have e : (u ++ [d]).map (Equiv.swap d x) = u ++ [x] := by
    rw [List.map_append, List.map_singleton, Equiv.swap_apply_left]
    congr 1
    conv_rhs => rw [← List.map_id u]
    apply List.map_congr_left
    intro c hc
    have := hu c hc
    exact Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)
  rw [← e, H_swap q hq N _ r d x (by omega) hx]

lemma H_split (hq : ∀ f : ℕ → ℕ, f.Injective → ∀ l, q (l.map f) = q l) (N : ℕ) (u : List ℕ)
    (r d : ℕ) (hu : ∀ c ∈ u, c < d) (hd : d ≤ N) :
    H q N u (r + 1) = ∑ x ∈ Finset.range d, H q N (u ++ [x]) r + (N - d) * H q N (u ++ [d]) r := by
  rw [H_succ, Fin.sum_univ_eq_sum_range (fun x => H q N (u ++ [x]) r) N,
    ← Finset.sum_range_add_sum_Ico _ hd]
  congr 1
  rw [Finset.sum_congr rfl (g := fun _ => H q N (u ++ [d]) r) fun x hx => by
    rw [Finset.mem_Ico] at hx
    exact H_fresh q hq N u r d x hu hx.1 hx.2]
  rw [Finset.sum_const, Nat.card_Ico, smul_eq_mul]

end engine

/-! Polynomials as coefficient lists, lowest degree first. -/

def padd : List ℤ → List ℤ → List ℤ
  | [], p => p
  | a :: p, [] => a :: p
  | a :: p, b :: p' => (a + b) :: padd p p'

def ev : List ℤ → ℤ → ℤ
  | [], _ => 0
  | a :: p, x => a + x * ev p x

lemma ev_padd : ∀ (p p' : List ℤ) (x : ℤ), ev (padd p p') x = ev p x + ev p' x
  | [], p, x => by simp [padd, ev]
  | a :: p, [], x => by simp [padd, ev]
  | a :: p, b :: p', x => by
    simp only [padd, ev, ev_padd p p' x]
    ring

lemma ev_map_mul (c : ℤ) : ∀ (p : List ℤ) (x : ℤ), ev (p.map (c * ·)) x = c * ev p x
  | [], x => by simp [ev]
  | a :: p, x => by
    simp only [List.map_cons, ev, ev_map_mul c p x]
    ring

def mulXs (d : ℤ) (p : List ℤ) : List ℤ := padd (0 :: p) (p.map (-d * ·))

lemma ev_mulXs (d : ℤ) (p : List ℤ) (x : ℤ) : ev (mulXs d p) x = (x - d) * ev p x := by
  rw [mulXs, ev_padd, ev_map_mul, ev]
  ring

def psum (l : List (List ℤ)) : List ℤ := l.foldr padd []

lemma ev_psum (x : ℤ) : ∀ l : List (List ℤ), ev (psum l) x = (l.map (ev · x)).sum
  | [] => by simp [psum, ev]
  | p :: l => by
    simp only [psum, List.foldr_cons, List.map_cons, List.sum_cons] at *
    rw [ev_padd, ← ev_psum x l, psum]

lemma list_range_sum (g : ℕ → ℤ) : ∀ d : ℕ, ((List.range d).map g).sum = ∑ x ∈ Finset.range d, g x
  | 0 => by simp
  | d + 1 => by
    rw [List.range_succ, List.map_append, List.sum_append, list_range_sum g d,
      Finset.sum_range_succ]
    simp

section engine2

variable (q : List ℕ → Bool)

/-- The count as a polynomial in the alphabet size. -/
def Pc (u : List ℕ) (d : ℕ) : ℕ → List ℤ
  | 0 => if q u then [1] else []
  | r + 1 => padd (psum ((List.range d).map fun x => Pc (u ++ [x]) d r))
      (mulXs d (Pc (u ++ [d]) (d + 1) r))

theorem H_eq_ev (hq : ∀ f : ℕ → ℕ, f.Injective → ∀ l, q (l.map f) = q l) (N : ℕ) :
    ∀ (r : ℕ) (u : List ℕ) (d : ℕ), (∀ c ∈ u, c < d) → d ≤ N →
      (H q N u r : ℤ) = ev (Pc q u d r) N
  | 0, u, d, _, _ => by
    rw [H_zero, Pc]
    split_ifs <;> simp [ev]
  | r + 1, u, d, hu, hd => by
    rw [H_split q hq N u r d hu hd, Pc, ev_padd, ev_psum, ev_mulXs, List.map_map,
      list_range_sum, Nat.cast_add, Nat.cast_sum, Nat.cast_mul, Nat.cast_sub hd]
    congr 1
    · refine Finset.sum_congr rfl fun x hx => ?_
      rw [Finset.mem_range] at hx
      refine H_eq_ev hq N r (u ++ [x]) d ?_ hd
      intro c hc
      rw [List.mem_append, List.mem_singleton] at hc
      rcases hc with hc | rfl
      · exact hu c hc
      · exact hx
    · rcases hd.lt_or_eq with hd' | rfl
      · rw [H_eq_ev hq N r (u ++ [d]) (d + 1) ?_ hd']
        intro c hc
        rw [List.mem_append, List.mem_singleton] at hc
        rcases hc with hc | rfl
        · have := hu c hc
          omega
        · omega
      · simp

end engine2

lemma sq_map {α β : Type*} (f : α → β) (hf : Function.Injective f) (l : List α) :
    SquarefreeWord (l.map f) ↔ SquarefreeWord l := by
  constructor
  · intro H u hu
    have h1 : (u ++ u).map f <:+: l.map f := hu.map f
    rw [List.map_append] at h1
    exact List.map_eq_nil_iff.1 (H _ h1)
  · intro H v hv
    obtain ⟨s, t, hst⟩ := hv
    obtain ⟨A, B, hl, hA, hB⟩ := List.map_eq_append_iff.1 hst.symm
    obtain ⟨A1, A2, hA12, hA1, hA2⟩ := List.map_eq_append_iff.1 hA
    obtain ⟨C1, C2, hC, hC1, hC2⟩ := List.map_eq_append_iff.1 hA2
    have h12 : C1 = C2 := (List.map_injective_iff.2 hf) (hC1.trans hC2.symm)
    have hin : C1 ++ C1 <:+: l := ⟨A1, B, by rw [hl, hA12, hC, h12]⟩
    rw [← hC1, H C1 hin, List.map_nil]

/-- The check that the kernel runs: no factor at position i of length m repeats at i + m. -/
def sfB (l : List ℕ) : Bool :=
  (List.range (l.length + 1)).all fun i => (List.range (l.length + 1)).all fun m =>
    !(decide (0 < m ∧ i + 2 * m ≤ l.length ∧ (l.drop i).take m = (l.drop (i + m)).take m))

lemma sfB_iff (l : List ℕ) : sfB l = true ↔ SquarefreeWord l := by
  unfold sfB
  simp only [List.all_eq_true, List.mem_range, Bool.not_eq_true', decide_eq_false_iff_not]
  constructor
  · intro H u hu
    obtain ⟨s, t, hst⟩ := hu
    by_contra hne
    have hlen : l.length = s.length + 2 * u.length + t.length := by
      rw [← hst]
      simp only [List.length_append]
      ring
    have hpos : 0 < u.length := List.length_pos_iff.2 hne
    apply H s.length (by omega) u.length (by omega)
    refine ⟨hpos, by omega, ?_⟩
    rw [← hst]
    have e1 : List.drop s.length (s ++ (u ++ u) ++ t) = u ++ (u ++ t) := by
      rw [List.append_assoc, List.drop_left, List.append_assoc]
    have e2 : List.drop (s.length + u.length) (s ++ (u ++ u) ++ t) = u ++ t := by
      rw [← List.drop_drop, e1, List.drop_left]
    rw [e1, e2, List.take_left, List.take_left]
  · intro H i _ m _ hc
    obtain ⟨hm, hle, heq⟩ := hc
    set u := (l.drop i).take m with hu
    have hlen : u.length = m := by
      rw [hu, List.length_take, List.length_drop]
      omega
    have hinf : u ++ u <:+: l := by
      refine ⟨l.take i, (l.drop i).drop (m + m), ?_⟩
      have h1 : (l.drop i).take (m + m) = u ++ u := by
        rw [List.take_add, List.drop_drop, ← heq]
      rw [List.append_assoc, ← h1, List.take_append_drop, List.take_append_drop]
    have := H u hinf
    rw [this] at hlen
    simp at hlen
    omega

lemma inv (f : ℕ → ℕ) (hf : f.Injective) (l : List ℕ) : sfB (l.map f) = sfB l := by
  apply Bool.eq_iff_iff.mpr
  rw [sfB_iff,sfB_iff,sq_map f hf]

set_option maxRecDepth 100000 in
lemma value : Pc sfB [] 0 6 = [0,2,-5,0,7,-5,1] := by decide +kernel

lemma poly (n : ℕ) : (a n : ℤ) =
    (n:ℤ)^6 + (n:ℤ)^5 - 3*(n:ℤ)^4 - 2*(n:ℤ)^3 + 2*(n:ℤ)^2 + n := by
  have e : a n = H sfB (n+1) [] 6 := by
    classical
    rw [a,Nat.card_eq_fintype_card,Fintype.card_subtype,Finset.card_filter,H]
    refine sum_congr rfl fun x _ => ?_
    simp only [List.nil_append,sfB_iff]
    rw [← sq_map Fin.val Fin.val_injective,List.map_ofFn]
    rfl
  rw [e,H_eq_ev sfB inv _ 6 [] 0 (by simp) (by omega),value]
  simp only [ev]
  push_cast
  ring

set_option maxHeartbeats 1400000 in
theorem OMA.solution : type_of% @OMA.S_oeis_a214945.main := by
  constructor
  · ring_nf
    ext (_|_|_|_|_|_|_|n) <;>
      simp only [map_add,map_sub,map_neg,← map_ofNat C,coeff_C_mul,coeff_mul_C,
        coeff_X_pow_mul',coeff_mul_X_pow',coeff_succ_X_mul,coeff_succ_mul_X,coeff_X_pow,coeff_mk] <;>
      simp [poly] <;> ring
  · intro n hn
    simp (disch := omega) only [poly,Nat.cast_sub,Nat.cast_ofNat]
    ring
