import TorusFiveOutside
import TorusFiveTrio
import TorusFiveMixture

/-! Groups on one fixed pair of low output digits. -/
namespace Torus.Five
open Torus.Pencil Finset
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
variable {T : Data}

def prefixLayer (T : Data) (a : ℤ) : Layer T where
  pts := univ.filter fun x => (25:ℤ) ∣ ((T x).val:ℤ)-a
  d := 2
  le := by decide
  a := a
  Z x := (((T x).val:ℤ)-a)/25
  value := by
    intro x h
    have := Int.mul_ediv_cancel' (mem_filter.mp h).2
    change ((T x).val:ℤ) = a + 25*((((T x).val:ℤ)-a)/25)
    rw [this];ring

namespace Layer
variable (L : Layer T) {i j h b : K} {x : I}

def group (i h j : K) := L.pts.filter fun x =>
  (25:ℤ) ∣ (x.val:ℤ)-(rep i+5*rep j) ∧ (L.Z x:K) = h

def Heavy (i h : K) := ∀ j, 2 ≤ (L.group i h j).card
def Marked (i h : K) := L.Heavy i h ∧ ∃ j, 3 ≤ (L.group i h j).card

theorem info (hx : x ∈ L.group i h j) :
    x ∈ L.pts ∧ (L.Z x:K) = h ∧ ∃ k : ℤ, (x.val:ℤ) = rep i + 5*(rep j+5*k) := by
  obtain ⟨m,⟨k,hk⟩,e⟩ := mem_filter.mp hx
  exact ⟨m,e,k,by omega⟩

theorem any_row (heavy : L.Heavy i h) (j : K) : (L.group i h j).Nonempty :=
  card_pos.mp (lt_of_lt_of_le (by decide : 0 < 2) (heavy j))

theorem row_slope (lev : L.d = 2) (hx : x ∈ L.group i h j)
    (rich : L.Heavy i b) (bh : b ≠ h) (s : K) (sn : s ≠ 0) : Outside T x 1 s := by
  let k := j+(b-h)/s
  obtain ⟨y,hy⟩ := L.any_row rich k
  obtain ⟨mx,ex,u,eu⟩ := L.info hx
  obtain ⟨my,ey,v,ev⟩ := L.info hy
  let z := rep k - rep j + 5*(v-u)
  have dx : (y.val:ℤ)-x.val = 5^1*z := by unfold z;rw [ev,eu];ring
  have q : (5:K) = 0 := by decide
  have ez : (z:K) = (b-h)/s := by simp [z,q,k]
  have nz : (z:K) ≠ 0 := ez.symm ▸ div_ne_zero (sub_ne_zero.mpr bh) sn
  have out : ¬ (25:ℤ) ∣ (y.val:ℤ)-x.val := by
    rintro ⟨d,hd⟩
    exact nz (by rw [show z = 5*d by omega];simp [q])
  apply cover (v:=L.Z y-L.Z x) out dx _ nz
  · rw [Int.cast_sub,ey,ex,ez,mul_div_cancel₀ _ sn]
  rw [L.value y my,L.value x mx,lev]
  ring

theorem across (lev : L.d = 2) (hx : x ∈ L.group i h j)
    (rich : ∀ l, L.Heavy l b) (bh : b ≠ h) (s : K) (sn : s ≠ 0) : Outside T x 2 s := by
  let l := i+(b-h)/s
  obtain ⟨y,hy⟩ := L.any_row (rich l) 0
  obtain ⟨mx,ex,u,eu⟩ := L.info hx
  obtain ⟨my,ey,v,ev⟩ := L.info hy
  let z := (y.val:ℤ)-x.val
  have dx : (y.val:ℤ)-x.val = 5^0*z := by simp [z]
  have q : (5:K) = 0 := by decide
  have ez : (z:K) = (b-h)/s := by unfold z;rw [ev,eu];simp [l,q]
  have nz : (z:K) ≠ 0 := ez.symm ▸ div_ne_zero (sub_ne_zero.mpr bh) sn
  have out : ¬ (25:ℤ) ∣ (y.val:ℤ)-x.val := by
    rintro ⟨d,hd⟩
    exact nz (by rw [show z = 5*(5*d) by unfold z;omega];simp [q])
  apply cover (v:=L.Z y-L.Z x) out dx _ nz
  · rw [Int.cast_sub,ey,ex,ez,mul_div_cancel₀ _ sn]
  rw [L.value y my,L.value x mx,lev]
  ring

#print axioms row_slope
#print axioms across
end Layer
end Torus.Five
