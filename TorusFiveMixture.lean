import TorusFiveSupport

/-! Two directions at a distinguished value suffice to rule out mixtures.
    Two varying rows impose a signed ratio on every constant row. -/
namespace Torus.Five
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
variable {f g : K → K} {C : K → Prop} {i j k y z s t : K}

def Narrow (f g : K → K) (i s t : K) :=
  ∀ j, j ≠ i → ∀ a, Entry f g j a → a ≠ f i →
    a = f i + s*(j-i) ∨ a = f i + t*(j-i)

def Apart (f g : K → K) (i y : K) :=
  ∀ a, Entry f g i a → ¬ Entry f g y a

theorem rays (two : ∀ i, f i ≠ g i) (h : Narrow f g i s t)
    (hy : Apart f g i y) :
    (f y = f i + s*(y-i) ∧ g y = f i + t*(y-i)) ∨
    (f y = f i + t*(y-i) ∧ g y = f i + s*(y-i)) := by
  have n : y ≠ i := by
    rintro rfl
    exact hy _ (Or.inl rfl) (Or.inl rfl)
  have f1 := h y n (f y) (Or.inl rfl) (fun e => hy _ (Or.inl e) (Or.inl rfl))
  have g1 := h y n (g y) (Or.inr rfl) (fun e => hy _ (Or.inl e) (Or.inr rfl))
  have := two y
  grind

theorem unique_ratio {a b : K} (yz : y ≠ z) (na : a ≠ 0)
    (hi : a*(z-i) = b*(y-i)) (hj : a*(z-j) = b*(y-j)) : i = j := by
  have ne : a ≠ b := by
    rintro rfl
    exact yz (sub_left_inj.mp (mul_left_cancel₀ na hi)).symm
  have eq : (a-b)*(i-j) = 0 := by linear_combination hj - hi
  exact sub_eq_zero.mp ((mul_eq_zero.mp eq).resolve_left (sub_ne_zero.mpr ne))

theorem ratio (two : ∀ i, f i ≠ g i) (h : Narrow f g i s t)
    (hy : Apart f g i y) (hz : Apart f g i z) :
    (f y-g y)*(z-i) = (f z-g z)*(y-i) ∨
    (f y-g y)*(z-i) = (g z-f z)*(y-i) := by
  rcases rays two h hy with ⟨a,b⟩|⟨a,b⟩ <;>
    rcases rays two h hz with ⟨c,d⟩|⟨c,d⟩ <;>
      rw [a,b,c,d]
  · left;ring
  · right;ring
  · right;ring
  · left;ring

theorem mixture (two : ∀ i, f i ≠ g i)
    (narrow : ∀ i, C i → ∃ s t, Narrow f g i s t)
    (apart : ∀ i y, C i → ¬ C y → Apart f g i y)
    (hi : C i) (hy : ¬ C y) (hz : ¬ C z) (yz : y ≠ z) : False := by
  obtain ⟨s,t,h⟩ := narrow i hi
  have clear (u : K) (e : Entry f g y (f i+u*(y-i))) : u ≠ 0 := by
    rintro rfl
    rw [zero_mul,add_zero] at e
    exact apart i y hi hy _ (Or.inl rfl) e
  have good : s ≠ 0 ∧ t ≠ 0 ∧ s ≠ t := by
    rcases rays two h (apart i y hi hy) with ⟨a,b⟩|⟨a,b⟩
    · exact ⟨clear s (Or.inl a.symm),clear t (Or.inr b.symm),by
        rintro rfl
        exact two y (a.trans b.symm)⟩
    exact ⟨clear s (Or.inr b.symm),clear t (Or.inl a.symm),by
      rintro rfl
      exact two y (a.trans b.symm)⟩
  have extra (u : K) (hu : u ≠ 0) (e : u = s ∨ u = t) :
      ∃ j, C j ∧ j ≠ i ∧ g i = f i+u*(j-i) := by
    let j := i + (g i-f i)/u
    have eq : g i = f i+u*(j-i) := by
      unfold j
      rw [add_sub_cancel_left,mul_div_cancel₀ _ hu]
      ring
    have ne : j ≠ i := by
      intro r
      rw [r,sub_self,mul_zero,add_zero] at eq
      exact two i eq.symm
    refine ⟨j,?_,ne,eq⟩
    by_contra nj
    apply apart i j hi nj _ (Or.inr rfl)
    rw [eq]
    rcases rays two h (apart i j hi nj) with ⟨a,b⟩|⟨a,b⟩ <;> unfold Entry <;> grind
  obtain ⟨j,hj,ji,ej⟩ := extra s good.1 (Or.inl rfl)
  obtain ⟨k,hk,ki,ek⟩ := extra t good.2.1 (Or.inr rfl)
  have jk : j ≠ k := by
    rintro rfl
    exact good.2.2 (mul_right_cancel₀ (sub_ne_zero.mpr ji) (add_left_cancel (ej.symm.trans ek)))
  have eq (x : K) (hx : C x) :
      (f y-g y)*(z-x) = (f z-g z)*(y-x) ∨ (f y-g y)*(z-x) = (g z-f z)*(y-x) := by
    obtain ⟨u,v,hh⟩ := narrow x hx
    exact ratio two hh (apart x y hx hy) (apart x z hx hz)
  have pair {x w b : K} (ne : x ≠ w)
      (hx : (f y-g y)*(z-x) = b*(y-x)) (hw : (f y-g y)*(z-w) = b*(y-w)) : False :=
    ne (unique_ratio yz (sub_ne_zero.mpr (two y)) hx hw)
  rcases eq i hi with a|a <;> rcases eq j hj with b|b <;> rcases eq k hk with c|c
  all_goals first | exact pair ji b a | exact pair ki c a | exact pair jk b c

theorem four {w : K} (two : ∀ i, f i ≠ g i)
    (hi : C i) (hj : C j) (hk : C k) (hw : C w)
    (ji : j ≠ i) (ki : k ≠ i) (wi : w ≠ i) (jk : j ≠ k) (jw : j ≠ w) (kw : k ≠ w)
    (h : Narrow f g i s t)
    (sep : ∀ a b u, C i → C a → C b → a ≠ i → b ≠ i → u ≠ 0 →
      Entry f g a (f i+u*(a-i)) → Entry f g b (f i+u*(b-i)) → a = b) : False := by
  let R (x u : K) := u ≠ 0 ∧ Entry f g x (f i+u*(x-i))
  have choices (x : K) (n : x ≠ i) : R x s ∨ R x t := by
    obtain ⟨a,v,ne⟩ : ∃ a, Entry f g x a ∧ a ≠ f i := by
      by_cases e : f x = f i
      · exact ⟨g x,Or.inr rfl,fun d => two x (e.trans d.symm)⟩
      exact ⟨f x,Or.inl rfl,e⟩
    have chosen (u : K) (e : a = f i + u*(x-i)) : R x u :=
      ⟨fun z => ne (by simpa [z] using e),e ▸ v⟩
    exact (h x n a v ne).imp (chosen s) (chosen t)
  have no {x y u : K} (nx : x ≠ i) (ny : y ≠ i) (cx : C x) (cy : C y)
      (n : x ≠ y) (a : R x u) (b : R y u) : False :=
    n (sep x y u hi cx cy nx ny a.1 a.2 b.2)
  rcases choices j ji with a|a <;> rcases choices k ki with b|b <;> rcases choices w wi with c|c
  all_goals first | exact no ji ki hj hk jk a b | exact no ji wi hj hw jw a c | exact no ki wi hk hw kw b c

#print axioms mixture
#print axioms four
end Torus.Five
