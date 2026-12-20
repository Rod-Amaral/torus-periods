import TorusFiveFlat25

/-! Digit coordinates for the final constant-prefix case. -/
namespace Torus.Five.Profile
open Torus.Pencil Finset
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
variable {T : Data}

structure Sheet (T : Data) where
  a : ℤ
  Z : I → ℤ
  code : ∀ u, ((T u).val:ℤ)=a+25*Z u

namespace Sheet

theorem exists_sheet (ht : Valid T) : Nonempty (Sheet T) := by
  obtain ⟨a,p⟩ := flat25 ht
  have dv (u : I) := Int.modEq_iff_dvd.mp (p u).symm
  choose Z h using dv
  exact ⟨a,Z,fun u => by have := h u;omega⟩

variable (P : Sheet T) {x y i k c h : K} {u : I}

def A (u : I) : K := P.Z u

def block (x : K) : Band T 0 where
  le := by decide
  a := P.a
  t := rep x
  idx := index x
  Z := fun i k => P.Z (index x i k)
  loc := digits x
  code := fun i k => P.code (index x i k)

def has (x c : K) := ∃ u : I, (u.val:K)=x ∧ P.A u=c

@[simp] theorem input (x i k : K) : ((index x i k).val:K)=x := by
  rw [← Int.cast_natCast,digits]
  simp [show (5:K) = 0 by decide]

theorem place (e : (P.block x).val i k=c) : P.has x c :=
  ⟨index x i k,input x i k,e⟩

theorem varied (ht : Valid T) (x c : K) :
    ∃ i k, (P.block x).val i k ≠ c := by
  obtain ⟨i,k,r⟩ := every125 ht x (P.a+25*rep c)
  refine ⟨i,k,fun e => r ?_⟩
  rw [P.code,Int.modEq_iff_dvd]
  have E := Torus.Five.digits (show (P.Z (index x i k):K)=c from e)
  exact ⟨-dropDigit (P.Z (index x i k)) c,by linear_combination -25*E⟩

theorem changes (ht : Valid T) (x c : K) : ∃ h, h ≠ c ∧ P.has x h := by
  obtain ⟨i,k,e⟩ := P.varied ht x c
  exact ⟨_,e,P.place rfl⟩

theorem slant (x c s : K) (sn : s ≠ 0) (e : (u.val:K) ≠ x)
    (q : P.A u=c+s*((u.val:K)-x)) : s ∈ (P.block x).slants c := by
  rw [Band.slant]
  refine ⟨sn,u,P.Z u-rep c,?_,?_,?_⟩
  · simpa only [block,cast_rep] using e
  · simp only [block,P.code];ring
  rw [Int.cast_sub,cast_rep]
  change P.A u-c=s*((u.val:K)-(rep x:K))
  rw [q,cast_rep,add_sub_cancel_left]

theorem see (yx : y ≠ x) (p : P.has y h) (ne : h ≠ c) :
    (h-c)/(y-x) ∈ (P.block x).slants c := by
  obtain ⟨u,e,g⟩ := p
  apply P.slant _ _ _ (div_ne_zero (sub_ne_zero.mpr ne) (sub_ne_zero.mpr yx)) (u:=u)
  · rw [e];exact yx
  rw [e,g,div_mul_cancel₀ _ (sub_ne_zero.mpr yx)]
  ring

#print axioms exists_sheet
#print axioms changes
end Sheet
end Torus.Five.Profile
