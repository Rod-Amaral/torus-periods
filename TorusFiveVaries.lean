import TorusFiveForce
import TorusFiveTerminal

/-! No twenty-five entries in a single input class coincide modulo 625. -/
namespace Torus.Five.Profile
open Torus.Pencil Finset
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
variable {T : Data}

theorem Band.no_constant (G : Band T 2) (ht : Valid T) (i a : K)
    (all : ∀ k, G.val i k = a) : False := by
  have dv (k : K) := five_dvd (G.Z i k-rep a) (by
    rw [Int.cast_sub,cast_rep]
    exact sub_eq_zero.mpr (all k))
  choose W w using dv
  let R : Terminal T := {
    idx := G.idx i
    W := W
    dx := G.horiz i
    dy := fun k l => by
      rw [G.vert]
      linear_combination 625*w l - 625*w k
  }
  let j := i+1
  have ji : j ≠ i := by simp [j]
  let s := (G.val j 0 - a)/(j-i)
  apply R.no_outside ht (s:=s)
  intro k
  apply G.another (l:=0) ji
  rw [all]
  unfold s
  rw [div_mul_cancel₀ _ (sub_ne_zero.mpr ji)]
  ring

theorem Band.impossible (G : Band T 2) (ht : Valid T) : False := by
  obtain ⟨i,a,h⟩ := G.constant ht
  exact G.no_constant ht i a h

def index (x i k : K) : I :=
  ⟨x.val+5*(i.val+5*k.val),by
    have := ZMod.val_lt x
    have vi := ZMod.val_lt i
    have vk := ZMod.val_lt k
    change x.val+5*(i.val+5*k.val) < 125
    omega⟩

theorem digits (x i k : K) :
    ((index x i k).val:ℤ) = rep x+5*(rep i+5*rep k) := by
  simp [index,rep]

def same (T : Data) (n : ℕ) (x : K) (a : ℤ) :=
  ∀ i k, ((T (index x i k)).val:ℤ) ≡ a [ZMOD (5:ℤ)^(n+2)]

def digitValue (T : Data) (n : ℕ) (x : K) (a : ℤ) (i k : K) : ℤ :=
  (((T (index x i k)).val:ℤ)-a)/5^(n+2)

def sectionOf {x : K} {a : ℤ} {n : ℕ} (h : same T n x a) (le : n ≤ 2) : Band T n where
  le := le
  a := a
  t := rep x
  idx := index x
  Z := digitValue T n x a
  loc := digits x
  code := by
    intro i k
    unfold digitValue
    rw [Int.mul_ediv_cancel' (Int.modEq_iff_dvd.mp (h i k).symm)]
    ring

theorem triple125 (ht : Valid T) {n : ℕ} {x : K} {a : ℤ}
    (h : same T n x a) (le : n ≤ 2) :
    ∃ i z, 3 ≤ (fiber (fun k => (digitValue T n x a i k:K)) z).card :=
  (sectionOf h le).repeated ht

theorem varies125 (ht : Valid T) (x : K) (a : ℤ) :
    ∃ i k, ¬ ((T (index x i k)).val:ℤ) ≡ a [ZMOD 625] := by
  by_contra! h
  exact (sectionOf (T:=T) (n:=2) (x:=x) (a:=a) h le_rfl).impossible ht

#print axioms triple125
#print axioms varies125
end Torus.Five.Profile
