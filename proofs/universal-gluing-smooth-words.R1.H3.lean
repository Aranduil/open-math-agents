import OMAReductions.R_universal_gluing_smooth_words_R1

-- Credit: @Qwert-ly

section

open OMA.S_universal_gluing_smooth_words OMA.R_universal_gluing_smooth_words_R1

namespace SmoothDerivativeLift

def flip (a : Nat) : Nat := if a = 1 then 2 else 1

def expand (a : Nat) : List Nat → List Nat
  | [] => []
  | k :: ks => List.replicate k a ++ expand (flip a) ks

lemma flip_ne {a : Nat} (ha : a = 1 ∨ a = 2) : flip a ≠ a := by
  rcases ha with rfl | rfl <;> decide

lemma flip_mem {a : Nat} (ha : a = 1 ∨ a = 2) : flip a = 1 ∨ flip a = 2 := by
  rcases ha with rfl | rfl <;> simp [flip]

lemma flip_flip {a : Nat} (ha : a = 1 ∨ a = 2) : flip (flip a) = a := by
  rcases ha with rfl | rfl <;> decide

lemma eq_flip_of_ne {a b : Nat} (ha : a = 1 ∨ a = 2) (hb : b = 1 ∨ b = 2) (hne : a ≠ b) :
    b = flip a := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp_all [flip]

lemma expand_append : ∀ (r1 r2 : List Nat) (a : Nat), (a = 1 ∨ a = 2) →
    expand a (r1 ++ r2) = expand a r1 ++ expand (if r1.length % 2 = 0 then a else flip a) r2
  | [], r2, a, _ => by simp [expand]
  | k :: ks, r2, a, ha => by
      have ih := expand_append ks r2 (flip a) (flip_mem ha)
      simp only [List.cons_append, expand, List.append_assoc]
      rw [ih]
      congr 1
      congr 1
      by_cases hpar : ks.length % 2 = 0
      · have hodd : (ks.length + 1) % 2 ≠ 0 := by omega
        simp [hpar, hodd]
      · have heven : (ks.length + 1) % 2 = 0 := by omega
        simp [hpar, heven, flip_flip ha]

lemma expand_mem : ∀ (r : List Nat) (a : Nat), (a = 1 ∨ a = 2) →
    ∀ x ∈ expand a r, x = 1 ∨ x = 2
  | [], _, _, _, hx => by simp [expand] at hx
  | k :: ks, a, ha, x, hx => by
      simp only [expand, List.mem_append, List.mem_replicate] at hx
      rcases hx with ⟨_, rfl⟩ | hmem
      · exact ha
      · exact expand_mem ks (flip a) (flip_mem ha) x hmem

lemma lengths_replicate_append : ∀ (k : Nat) (a : Nat) (rest : List Nat),
    1 ≤ k → rest.head? ≠ some a →
    lengths (List.replicate k a ++ rest) = k :: lengths rest
  | 0, _, _, hk, _ => by omega
  | 1, a, rest, _, hdiff => by
      cases rest with
      | nil => rfl
      | cons y ys =>
          have ne : a ≠ y := fun h => hdiff (congrArg some h.symm)
          simp [lengths, ne]
  | k + 2, a, rest, _, hdiff => by
      have ih := lengths_replicate_append (k + 1) a rest (by omega) hdiff
      simp only [List.replicate_succ, List.cons_append, lengths] at ih ⊢
      rw [ih]
      simp

lemma expand_head_ne {a : Nat} (ha : a = 1 ∨ a = 2) (r : List Nat) (hpos : ∀ k ∈ r, 1 ≤ k) :
    (expand (flip a) r).head? ≠ some a := by
  cases r with
  | nil => simp [expand]
  | cons k ks =>
      have hk := hpos k (by simp)
      cases k with
      | zero => omega
      | succ m => simpa [expand, List.replicate_succ] using flip_ne ha

lemma lengths_expand : ∀ (r : List Nat) (a : Nat),
    (a = 1 ∨ a = 2) → (∀ k ∈ r, 1 ≤ k) →
    lengths (expand a r) = r
  | [], _, _, _ => by simp [expand, lengths]
  | k :: ks, a, ha, hpos => by
      rw [List.forall_mem_cons] at hpos
      rw [expand, lengths_replicate_append _ _ _ hpos.1 (expand_head_ne ha ks hpos.2),
        lengths_expand ks _ (flip_mem ha) hpos.2]

lemma expand_lengths (x : Nat) (w : List Nat) (h : ∀ z ∈ x :: w, z = 1 ∨ z = 2) :
    expand x (lengths (x :: w)) = x :: w := by
  induction w generalizing x with
  | nil => rfl
  | cons y rest ih =>
    rw [List.forall_mem_cons] at h
    have step := ih y h.2
    rw [lengths]
    by_cases e : x = y
    · subst y
      obtain ⟨k,ks,hk⟩ := List.exists_cons_of_ne_nil (lengths_ne_nil (x :: rest) (by simp))
      rw [hk,expand] at step
      simpa only [if_true,hk,List.headD_cons,List.tail_cons,expand,List.replicate_succ,
        List.cons_append] using congrArg (List.cons x) step
    · rw [if_neg e,expand,← eq_flip_of_ne h.1 (h.2 y (by simp)) e,step]
      rfl

lemma trim_decomp (l : List Nat) (hne : l ≠ []) (hle : ∀ k ∈ l, 1 ≤ k ∧ k ≤ 2) :
    (∃ lu ru : List Nat, (lu = [] ∨ lu = [1]) ∧ (ru = [] ∨ ru = [1]) ∧
      l = lu ++ (trim (trim l).reverse).reverse ++ ru ∧
      (lu = [] → ((trim (trim l).reverse).reverse).head? = some 2)) ∧
    ∃ lv rv : List Nat, (lv = [] ∨ lv = [1]) ∧ (rv = [] ∨ rv = [1]) ∧
      l = lv ++ (trim (trim l).reverse).reverse ++ rv ∧
      (rv = [] → ((trim (trim l).reverse).reverse).getLast? = some 2) := by
  obtain ⟨x, xs, rfl⟩ := List.exists_cons_of_ne_nil hne
  have hx := hle x (by simp)
  rcases List.eq_nil_or_concat xs with rfl | ⟨m, z, rfl⟩
  · obtain rfl | rfl : x = 1 ∨ x = 2 := by omega
    · exact ⟨⟨[1], [], by simp [trim]⟩, [], [1], by simp [trim]⟩
    · exact ⟨⟨[], [], by simp [trim]⟩, [], [], by simp [trim]⟩
  · have hz := hle z (by simp)
    obtain rfl | rfl : x = 1 ∨ x = 2 := by omega
    all_goals obtain rfl | rfl : z = 1 ∨ z = 2 := by omega
    · exact ⟨⟨[1], [1], by simp [trim]⟩, [1], [1], by simp [trim]⟩
    · exact ⟨⟨[1], [], by simp [trim]⟩, [1], [], by simp [trim]⟩
    · exact ⟨⟨[], [1], by simp [trim]⟩, [], [1], by simp [trim]⟩
    · exact ⟨⟨[], [], by simp [trim]⟩, [], [], by simp [trim, List.getLast?_cons]⟩

lemma split_list_three (z : List Nat) (a b : Nat) (hab : a + b ≤ z.length) :
    ∃ zL zM zR : List Nat, z = zL ++ zM ++ zR ∧ zL.length = a ∧ zR.length = b := by
  refine ⟨z.take a, (z.drop a).take (z.length - a - b), (z.drop a).drop (z.length - a - b), ?_, ?_, ?_⟩
  · rw [List.append_assoc, List.take_append_drop, List.take_append_drop]
  · simp; omega
  · simp; omega

lemma expand_prefix_of_single (a : Nat) (ha : a = 1 ∨ a = 2) (pref : List Nat) (k : Nat) (hk : 1 ≤ k) :
    ∃ tail : List Nat, expand a (pref ++ [k]) = expand a (pref ++ [1]) ++ tail := by
  rw [expand_append pref [k] a ha, expand_append pref [1] a ha]
  cases k with
  | zero => omega
  | succ n =>
    exact ⟨List.replicate n (if pref.length % 2 = 0 then a else flip a), by simp [expand, List.replicate_succ]⟩

lemma expand_suffix_of_single (a : Nat) (suf : List Nat) (k : Nat) (hk : 1 ≤ k) :
    ∃ head : List Nat, expand a (k :: suf) = head ++ expand a (1 :: suf) := by
  cases k with
  | zero => omega
  | succ n =>
    exact ⟨List.replicate n a, by simp [expand, List.replicate_succ', List.append_assoc]⟩

end SmoothDerivativeLift

open SmoothDerivativeLift

theorem OMA.solution : OMA.R_universal_gluing_smooth_words_R1.H3 := by
  intro u v hu hv hsu hsv hbridges
  obtain ⟨au, us, rfl⟩ := List.exists_cons_of_ne_nil hu
  obtain ⟨av, vs, rfl⟩ := List.exists_cons_of_ne_nil hv
  have hau := (hsu 0).1 au (List.mem_cons_self ..)
  have hav := (hsv 0).1 av (List.mem_cons_self ..)
  have bounds {w} (hw : Smooth w) (k) (hk : k ∈ lengths w) : 1 ≤ k ∧ k ≤ 2 :=
    ⟨lengths_pos w k hk, (hw 0).2 k hk⟩
  obtain ⟨⟨lu, ru, hlu_c, hru_c, hu_dec, hlu_empty⟩, -⟩ :=
    trim_decomp _ (lengths_ne_nil _ hu) (bounds hsu)
  obtain ⟨-, lv, rv, hlv_c, hrv_c, hv_dec, hrv_empty⟩ :=
    trim_decomp _ (lengths_ne_nil _ hv) (bounds hsv)
  have hru_le : ru.length ≤ 1 := by rcases hru_c with rfl | rfl <;> simp
  have hlv_le : lv.length ≤ 1 := by rcases hlv_c with rfl | rfl <;> simp
  let b : Nat := lu.length + (deriv (au :: us)).length + lv.length + (if au = av then 0 else 1)
  rcases hbridges b with ⟨z, hz_ge, hz_par, hsm_mid⟩
  have hmid_bounds : ∀ k ∈ deriv (au :: us) ++ z ++ deriv (av :: vs), 1 ≤ k ∧ k ≤ 2 := by
    intro k hk
    rcases (hsm_mid 0).1 k hk with rfl | rfl <;> omega
  rcases split_list_three z ru.length lv.length (by omega) with
    ⟨zL, zM, zR, hz_split, hzL_len, hzR_len⟩
  let mid := deriv (au :: us) ++ z ++ deriv (av :: vs)
  let R := lu ++ mid ++ rv
  have hR_bounds : ∀ k ∈ R, 1 ≤ k ∧ k ≤ 2 := by
    intro k hk
    simp only [R, List.mem_append] at hk
    rcases hk with (h1 | h2) | h3
    · rcases hlu_c with rfl | rfl <;> simp at h1
      omega
    · exact hmid_bounds k h2
    · rcases hrv_c with rfl | rfl <;> simp at h3
      omega
  let W := expand au R
  have hlen_W : lengths W = R :=
    lengths_expand R au hau (fun k hk => (hR_bounds k hk).1)
  have htrim_R : trim R = mid ++ rv := by
    rcases hlu_c with rfl | rfl
    · obtain ⟨ys, hys⟩ : ∃ ys, deriv (au :: us) = 2 :: ys := List.head?_eq_some_iff.1 (hlu_empty rfl)
      simp [R, mid, hys, trim]
    · simp [R, trim]
  have hderiv_W : deriv W = mid := by
    unfold deriv
    rw [hlen_W, htrim_R]
    rcases hrv_c with rfl | rfl
    · obtain ⟨ys, hys⟩ : ∃ ys, deriv (av :: vs) = ys ++ [2] :=
        List.getLast?_eq_some_iff.1 (hrv_empty rfl)
      simp [mid, hys, trim]
    · simp [trim]
  have hW_smooth : Smooth W := by
    intro n
    cases n with
    | zero =>
        simp only [level]
        refine ⟨expand_mem R au hau, ?_⟩
        rw [hlen_W]
        exact fun k hk => (hR_bounds k hk).2
    | succ m =>
        rw [← level_deriv W m, hderiv_W]
        exact hsm_mid m
  have hR_split : R = (lu ++ deriv (au :: us) ++ zL) ++ zM ++ (zR ++ deriv (av :: vs) ++ rv) := by
    simp only [R, mid, hz_split, List.append_assoc]
  change lengths (au :: us) = lu ++ deriv (au :: us) ++ ru at hu_dec
  change lengths (av :: vs) = lv ++ deriv (av :: vs) ++ rv at hv_dec
  have hu_exp := expand_lengths au us (hsu 0).1
  have hv_exp := expand_lengths av vs (hsv 0).1
  rw [hu_dec] at hu_exp
  rw [hv_dec] at hv_exp
  have hpref : ∃ ptail : List Nat,
      expand au (lu ++ deriv (au :: us) ++ zL) = (au :: us) ++ ptail := by
    rcases hru_c with rfl | rfl
    · obtain rfl : zL = [] := List.eq_nil_of_length_eq_zero hzL_len
      exact ⟨[], by rw [hu_exp,List.append_nil]⟩
    · obtain ⟨k, rfl⟩ := List.length_eq_one_iff.1 hzL_len
      obtain ⟨ptail, hptail⟩ := expand_prefix_of_single au hau
        (lu ++ deriv (au :: us)) k (hmid_bounds k (by simp [hz_split])).1
      exact ⟨ptail, by rw [hptail,hu_exp]⟩
  have hsuf : ∃ shead : List Nat,
      expand av (zR ++ deriv (av :: vs) ++ rv) = shead ++ (av :: vs) := by
    rcases hlv_c with rfl | rfl
    · obtain rfl : zR = [] := List.eq_nil_of_length_eq_zero hzR_len
      exact ⟨[], by rw [hv_exp]; rfl⟩
    · obtain ⟨k, rfl⟩ := List.length_eq_one_iff.1 hzR_len
      obtain ⟨shead, hshead⟩ := expand_suffix_of_single av
        (deriv (av :: vs) ++ rv) k (hmid_bounds k (by simp [hz_split])).1
      rw [List.append_assoc,List.singleton_append] at hv_exp
      exact ⟨shead, by rw [List.append_assoc,List.singleton_append,hshead,hv_exp]⟩
  have hletter : (if ((lu ++ deriv (au :: us) ++ zL) ++ zM).length % 2 = 0 then au
      else flip au) = av := by
    have := congrArg List.length hz_split
    simp only [b, List.length_append] at hz_par this ⊢
    rcases hau with rfl | rfl <;> rcases hav with rfl | rfl <;>
      simp [SmoothDerivativeLift.flip] at hz_par ⊢ <;> omega
  obtain ⟨ptail, hptail⟩ := hpref
  obtain ⟨shead, hshead⟩ := hsuf
  change Smooth (expand au R) at hW_smooth
  rw [hR_split, expand_append _ _ au hau, expand_append _ _ au hau,
    hletter, hptail, hshead] at hW_smooth
  exact ⟨ptail ++ expand
    (if (lu ++ deriv (au :: us) ++ zL).length % 2 = 0 then au else flip au) zM ++
    shead, by simpa only [List.append_assoc] using hW_smooth⟩

end
