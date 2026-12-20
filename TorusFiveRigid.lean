import TorusFiveFlat

/-! A five-point arc over F5 has a column in which no replacement
    ordinate can avoid all inclined secants through the other points. -/
namespace Torus.Five.Profile.Density
open Test
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

def sharp (a b c d e : K) :=
  a+c ≠ 2*b ∧ b+d ≠ 2*c ∧ c+e ≠ 2*d ∧ d+a ≠ 2*e ∧ e+b ≠ 2*a

instance (a b c d e : K) : Decidable (sharp a b c d e) := by unfold sharp;infer_instance

set_option maxHeartbeats 4500000 in
set_option maxRecDepth 8192 in
theorem rigid : ∀ a b c d : K,
    sharp 0 a b c d → sharp 0 b d a c →
    (∀ x, cycle x a b c d → cycle x b d a c → x=0) ∨
    (∀ x, cycle 0 x b c d → cycle 0 b d x c → x=a) := by
  decide +kernel

def Sharp (f : K → K) :=
  ∀ i j k, i+k=2*j → i ≠ k → f i+f k ≠ 2*f j

def Loose (f : K → K) :=
  ∀ i j k, i+k=2*j → i ≠ k → allowed (f i) (f j) (f k)

theorem shift (f : K → K) (h : Loose f) (z : K) (i j k : K)
    (e : i+k=2*j) (ne : i ≠ k) : allowed (f i-z) (f j-z) (f k-z) := by
  rcases h i j k e ne with q|q
  · exact Or.inl (by rw [q])
  right
  intro u
  apply q
  linear_combination u

theorem cycles (f : K → K) (h : Loose f) (z : K) :
    cycle (f 0-z) (f 1-z) (f 2-z) (f 3-z) (f 4-z) ∧
    cycle (f 0-z) (f 2-z) (f 4-z) (f 1-z) (f 3-z) :=
  ⟨⟨shift f h z 0 1 2 (by decide) (by decide),shift f h z 1 2 3 (by decide) (by decide),
    shift f h z 2 3 4 (by decide) (by decide),shift f h z 3 4 0 (by decide) (by decide),
    shift f h z 4 0 1 (by decide) (by decide)⟩,
   ⟨shift f h z 0 2 4 (by decide) (by decide),shift f h z 2 4 1 (by decide) (by decide),
    shift f h z 4 1 3 (by decide) (by decide),shift f h z 1 3 0 (by decide) (by decide),
    shift f h z 3 0 2 (by decide) (by decide)⟩⟩

theorem anchored (f : K → K) (h : Sharp f)
    (alt : ∀ i, ∃ g : K → K, Loose g ∧ g i ≠ f i ∧ ∀ j, j ≠ i → g j = f j) : False := by
  have p (i j k : K) (e : i+k=2*j) (ne : i ≠ k) :
      f i-f 0 + (f k-f 0) ≠ 2*(f j-f 0) := by
    intro q
    apply h i j k e ne
    linear_combination q
  have q : ∀ a b c d e : K, a+c=2*b → b+d=2*c → c+e=2*d → d+a=2*e → e+b=2*a →
      a≠c → b≠d → c≠e → d≠a → e≠b →
      sharp (f a-f 0) (f b-f 0) (f c-f 0) (f d-f 0) (f e-f 0) := by
    intro a b c d e h1 h2 h3 h4 h5 n1 n2 n3 n4 n5
    exact ⟨p _ _ _ h1 n1,p _ _ _ h2 n2,p _ _ _ h3 n3,p _ _ _ h4 n4,p _ _ _ h5 n5⟩
  have u := q 0 1 2 3 4 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have v := q 0 2 4 1 3 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  rw [sub_self] at u v
  rcases rigid _ _ _ _ u v with eq|eq
  · obtain ⟨g,hg,ne,same⟩ := alt 0
    have H := cycles g hg (f 0)
    rw [same 1 (by decide),same 2 (by decide),same 3 (by decide),same 4 (by decide)] at H
    exact ne (sub_eq_zero.mp (eq _ H.1 H.2))
  obtain ⟨g,hg,ne,same⟩ := alt 1
  have H := cycles g hg (f 0)
  rw [same 0 (by decide),same 2 (by decide),same 3 (by decide),same 4 (by decide),sub_self] at H
  exact ne (sub_left_inj.mp (eq _ H.1 H.2))

#print axioms anchored
end Torus.Five.Profile.Density
