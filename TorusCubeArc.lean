import TorusCubeConic
import TorusCubeHoles

/-!
Select one point on each vertical pair of a conic so all chord norms
are nonsquares. Transform three missing directions to 0, t and t-1.
-/
namespace Torus.Cube
open Finset
variable {p : ℕ} [Fact p.Prime]
local notation "F" => ZMod p

variable {e d x y a b r s : ZMod p}

def Keep (e a b x y : F) : Prop :=
  (a,b) = (x,y) ∨ ¬IsSquare (Q e (x-a) (y-b))

theorem choose_sign (hp : 7 ≤ p) (he : e ≠ 0) (hd : ¬IsSquare d) (ho : Q e a b = -e*d)
    (h : Q e x y = -e*d) : ∃ z, Q e x z = -e*d ∧ Keep e a b x z := by
  have hn : Q e x (-y) = -e*d := by simpa [Q] using h
  by_cases k : Keep e a b x y
  · exact ⟨_,h,k⟩
  refine ⟨_,hn,?_⟩
  by_contra kk
  simp only [Keep,not_or,not_not] at k kk
  have hy : y ≠ 0 := by
    intro hy
    apply hd
    refine (isSquare_iff_exists_sq _).mpr ⟨x,?_⟩
    apply mul_left_cancel₀ he
    unfold Q at h
    rw [hy] at h
    linear_combination h
  have neq : (x,y) ≠ (x,-y) := by
    intro hx
    have := congrArg Prod.snd hx
    change y = -y at this
    exact (mul_ne_zero (two hp) hy) (by linear_combination this)
  apply triangle he hd ho h hn k.1 kk.1 neq
  exact (k.2.mul kk.2).mul (by simp [Q,IsSquare.sq])

theorem color (hp : 7 ≤ p) (he : e ≠ 0) (hd : ¬IsSquare d) (ho : Q e a b = -e*d)
    (hx : Q e x y = -e*d) (hr : Q e r s = -e*d)
    (kx : Keep e a b x y) (kr : Keep e a b r s) (h : x ≠ r) :
    ¬IsSquare (Q e (r-x) (s-y)) := by
  by_cases ax : (a,b) = (x,y)
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj ax
    exact kr.resolve_left (fun e => h (Prod.mk.inj e).1)
  by_cases ar : (a,b) = (r,s)
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj ar
    rw [show Q e (a-x) (b-y) = Q e (x-a) (y-b) by unfold Q; ring]
    exact kx.resolve_left ax
  intro hs
  exact triangle he hd ho hx hr ax ar (fun eq => h (Prod.mk.inj eq).1)
    ((ns_mul hp (kx.resolve_left ax) (kr.resolve_left ar)).mul hs)

def Arc (D : F → Prop) (t : F) (g : F → F) : Prop :=
  (∀ x y, D x → D y → x ≠ y → ∀ u : F, u = 0 ∨ u = t ∨ u = t-1 →
    g y - g x ≠ u*(y-x)) ∧
  ∀ x y z, D x → D y → D z → x ≠ y → x ≠ z → y ≠ z →
    (y-x)*(g z-g x) ≠ (z-x)*(g y-g x)

theorem conic_arc (hp : 7 ≤ p) (he : e ≠ 0) (hd : ¬IsSquare d) (D : F → Prop)
    (hD : ∀ x, D x → IsSquare (e*(x^2-d))) {t : F} (holes : Holes e t) :
    ∃ g : F → F, Arc D t g := by
  classical
  by_cases hs : ∃ x, D x
  case neg =>
    exact ⟨fun _ => 0,fun x _ hx => (hs ⟨x,hx⟩).elim,fun x _ _ hx => (hs ⟨x,hx⟩).elim⟩
  obtain ⟨m,hm⟩ := hs
  have P (x : F) (hx : D x) : ∃ y, Q e x y = -e*d := by
    obtain ⟨y,hy⟩ := (isSquare_iff_exists_sq _).mp (hD x hx)
    exact ⟨y,by unfold Q; rw [← hy]; ring⟩
  obtain ⟨n,ho⟩ := P m hm
  have S (x : F) : ∃ y, D x → Q e x y = -e*d ∧ Keep e m n x y := by
    by_cases h : D x
    · obtain ⟨y,hy⟩ := P x h
      obtain ⟨z,hz⟩ := choose_sign hp he hd ho hy
      exact ⟨z,fun _ => hz⟩
    exact ⟨0,fun hx => (h hx).elim⟩
  choose f hf using S
  obtain ⟨v,k,hk,hv,h1,h2⟩ := holes
  let g (x : F) := (f x-v*x)/k
  have fg (x : F) : f x = k*g x+v*x := by dsimp [g]; rw [mul_div_cancel₀ _ hk]; ring
  refine ⟨g,?_,?_⟩
  · intro x y hx hy xy u hu eq
    have hu' : IsSquare ((v+k*u)^2-e) := by
      rcases hu with rfl|rfl|rfl
      · simpa using hv
      · exact h1
      · exact h2
    apply color hp he hd ho (hf x hx).1 (hf y hy).1 (hf x hx).2 (hf y hy).2 xy
    rw [show Q e (y-x) (f y-f x) = (y-x)^2*((v+k*u)^2-e) by
      unfold Q
      rw [fg x,fg y,show g y = g x+u*(y-x) by linear_combination eq]
      ring]
    exact (IsSquare.sq _).mul hu'
  · intro x y z hx hy hz xy xz yz eq
    apply triangle he hd (hf x hx).1 (hf y hy).1 (hf z hz).1
      (fun h => xy (Prod.mk.inj h).1) (fun h => xz (Prod.mk.inj h).1)
      (fun h => yz (Prod.mk.inj h).1)
    have det : (y-x)*(f z-f x)-(f y-f x)*(z-x) = 0 := by
      rw [fg x,fg y,fg z]
      linear_combination k*eq
    rw [triangle_eq (hf x hx).1 (hf y hy).1 (hf z hz).1,det]
    simp

end Torus.Cube
