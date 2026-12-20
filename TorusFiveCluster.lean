import TorusFiveDense
import TorusFiveAssemble

/-! Any collection of full rows of a block with a common output prefix. -/
namespace Torus.Five.Profile
open Torus.Pencil Finset
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
variable {T : Data} {d : ℕ} {a : ℤ}

structure Cluster (T : Data) (d : ℕ) (a : ℤ) where
  le : d ≤ 3
  x : K
  b : K
  rows : Finset K
  Z : K → K → ℤ
  code : ∀ i ∈ rows, ∀ k, ((T (index x i k)).val:ℤ) = a + 5^d*(rep b + 5*Z i k)

namespace Cluster
variable (G : Cluster T d a) {i j k l : K}

def val (i k : K) : K := G.Z i k
def idx (i k : K) := index G.x i k

theorem loc (i k : K) : ((G.idx i k).val:ℤ) = rep G.x+5*(rep i+5*rep k) :=
  digits G.x i k

theorem value (hi : i ∈ G.rows) (k : K) :
    ((T (G.idx i k)).val:ℤ) = a+5^d*(rep G.b+5*G.Z i k) := G.code i hi k

theorem horiz (i k l : K) : ((G.idx i l).val:ℤ)-(G.idx i k).val=25*(rep l-rep k) := by
  rw [G.loc,G.loc];ring

theorem vert (hi : i ∈ G.rows) (k l : K) :
    ((T (G.idx i l)).val:ℤ)-(T (G.idx i k)).val=5^(d+1)*(G.Z i l-G.Z i k) := by
  rw [G.value hi,G.value hi];ring

theorem inj (i : K) : Function.Injective (G.idx i) := by
  intro k l e
  have r := G.horiz i k l
  rw [e] at r
  have h : rep k=rep l := by omega
  simpa only [cast_rep] using congrArg (Int.cast (R:=K)) h

theorem disjoint (ij : i ≠ j) : G.idx i k ≠ G.idx j l := by
  intro e
  have r := G.loc i k
  rw [e,G.loc] at r
  have h : rep i-rep j = 5*(rep l-rep k) := by omega
  have q := congrArg (Int.cast (R:=K)) h
  simp [show (5:K)=0 by decide,sub_eq_zero] at q
  exact ij q

theorem another {s : K} (hi : i ∈ G.rows) (hj : j ∈ G.rows) (ji : j ≠ i)
    (e : G.val j l = G.val i k + s*(j-i)) : Outside T (G.idx i k) d s := by
  let u := rep j-rep i+5*(rep l-rep k)
  have ue : (u:K) = j-i := by simp [u,show (5:K) = 0 by decide]
  have un : (u:K) ≠ 0 := by rw [ue];exact sub_ne_zero.mpr ji
  have dx : ((G.idx j l).val:ℤ)-(G.idx i k).val = (5:ℤ)^1*u := by
    rw [G.loc,G.loc]
    unfold u
    ring
  apply cover (j:=1) (y:=G.idx j l) _ dx (v:=G.Z j l-G.Z i k) _ un
  · rw [ue,Int.cast_sub]
    unfold val at e
    linear_combination e
  · rw [dx]
    rintro ⟨w,hw⟩
    exact un ((ZMod.intCast_zmod_eq_zero_iff_dvd u 5).mpr ⟨w,by norm_num at hw;omega⟩)
  rw [G.value hi,G.value hj]
  ring

def slice (hi : i ∈ G.rows) (c : K) : Slice T d (fiber (G.val i) c) where
  le := G.le
  idx := G.idx i
  inj := G.inj i
  Z := fun k => dropDigit (G.Z i k) c
  dx := G.horiz i
  dy := fun k hk l hl => by
    have r : (G.Z i k:K)=c := (mem_filter.mp hk).2
    have p : (G.Z i l:K)=c := (mem_filter.mp hl).2
    conv_lhs => rw [G.vert hi,Torus.Five.digits p,Torus.Five.digits r]
    ring

#print axioms another
#print axioms slice
end Cluster
end Torus.Five.Profile
