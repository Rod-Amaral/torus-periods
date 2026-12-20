import TorusFiveAnchor

/-! A balanced inclination forces identical counts in all five rows. -/
namespace Torus.Five.Profile.Test
open Torus.Pencil Finset
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
variable {f : K → K → K} {A D s : K}

def pattern (f : K → K → K) (b c A D i : K) := vector (paint (f (b+D*i)) c A)

theorem read (f : K → K → K) (an : A ≠ 0) (b c D i y : K) :
    (pattern f b c A D i).get y = (fiber (f (b+D*i)) (c+A*y)).card := by
  rw [pattern,vector_get,fiber_paint _ _ an]

theorem valid (an : A ≠ 0) (dn : D ≠ 0) (b c : K)
    (test : ∀ s, s ≠ 0 → ∀ t, Rules (Counts f s t)) :
    Legal (pattern f b c A D) := by
  intro r rn t
  let v := A*r/D
  have vn : v ≠ 0 := div_ne_zero (mul_ne_zero an rn) dn
  have e : v*D=A*r := div_mul_cancel₀ _ dn
  apply minor (permute (test v vn (c+A*t-v*b)) b dn)
  intro i
  rw [read f an,Counts,show v*(b+D*i)+(c+A*t-v*b) = c+A*(t+r*i) by
    linear_combination i*e]

theorem even (an : A ≠ 0) (dn : D ≠ 0) (scale : s*D=A) (b c : K)
    (lim : ∀ z, ∑ i, Counts f s z i ≤ 5) : Even (pattern f b c A D) := by
  intro z
  let t := c+A*z-s*b
  have eq : ∑ i, (pattern f b c A D i).get (z+i) = 5 := by
    apply Eq.trans _ (equalize lim t)
    rw [← (shift b D dn).sum_comp (Counts f s t)]
    apply sum_congr rfl
    intro i _
    change _ = (fiber (f (b+D*i)) (s*(b+D*i)+t)).card
    rw [read f an,show s*(b+D*i)+t=c+A*(z+i) by unfold t;linear_combination i*scale]
  rwa [expandN,add_zero] at eq

theorem identical (cle : ∀ i, Clean (f i)) (test : ∀ s, s ≠ 0 → ∀ t, Rules (Counts f s t))
    (sn : s ≠ 0) (lim : ∀ z, ∑ i, Counts f s z i ≤ 5)
    (b c : K) (rich : 3 ≤ (fiber (f b) c).card) :
    ∀ j y, (fiber (f j) y).card = (fiber (f b) y).card := by
  obtain ⟨A,an,ok⟩ := select (cle b) rich
  let D := A/s
  have dn : D ≠ 0 := div_ne_zero an sn
  have scale : s*D=A := mul_div_cancel₀ _ sn
  have start : check (pattern f b c A D 0) = true := by simpa [pattern] using ok
  have eq := sound (fun i => in_list (clean (cle (b+D*i)) c an)) (valid an dn b c test)
    (even an dn scale b c lim) start
  intro j y
  obtain ⟨i,hi⟩ := (shift b D dn).surjective j
  obtain ⟨z,hz⟩ := (shift c A an).surjective y
  change b+D*i=j at hi
  change c+A*z=y at hz
  have w := congrArg (fun r : V => r.get z) (eq i)
  change (pattern f b c A D i).get z = (pattern f b c A D 0).get z at w
  rwa [read f an,read f an,hi,hz,mul_zero,add_zero] at w

#print axioms identical
end Torus.Five.Profile.Test
