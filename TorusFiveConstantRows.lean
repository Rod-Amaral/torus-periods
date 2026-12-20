import TorusFiveThreeTwo

/-! A restriction on actual row counts, without auxiliary digit variables. -/
namespace Torus.Five.Profile
open Torus.Pencil Finset
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
variable {T : Data} {x y : K} {c e : ℤ}

def constantRows (T : Data) (x : K) (c : ℤ) := univ.filter (fun i =>
  ∀ k : K, ((T (index x i k)).val:ℤ) ≡ c [ZMOD 625])

def lastCluster (T : Data) (x : K) (c a : ℤ) (eq : c ≡ a [ZMOD 125]) :
    Cluster T 3 a where
  le := le_rfl
  x := x
  b := ((c-a)/125 : ℤ)
  rows := constantRows T x c
  Z i k := (((T (index x i k)).val:ℤ)-a-125*rep (((c-a)/125 : ℤ):K))/625
  code := by
    intro i hi k
    have low : ((T (index x i k)).val:ℤ) ≡ c [ZMOD 625] := (mem_filter.mp hi).2 k
    have E := Int.mul_ediv_cancel' (Int.modEq_iff_dvd.mp eq.symm)
    let v := (c-a)/125
    have R : 125*v=c-a := E
    obtain ⟨n,hn⟩ := five_dvd (v-rep (v:K)) (by simp)
    obtain ⟨u,hu⟩ := Int.modEq_iff_dvd.mp low.symm
    have dv : (625:ℤ) ∣ ((T (index x i k)).val:ℤ)-a-125*rep (v:K) :=
      ⟨u+n,by omega⟩
    change ((T (index x i k)).val:ℤ)=a+125*(rep (v:K)+5*_)
    have q := Int.mul_ediv_cancel' dv
    linear_combination -q

theorem three_two125 (ht : Valid T) (diff : y ≠ x) (eq : e ≡ c [ZMOD 125])
    (big : 3 ≤ (constantRows T x c).card) : (constantRows T y e).card ≤ 1 := by
  by_contra! h
  exact Cluster.terminal_pair (G:=lastCluster T x c c (Int.ModEq.refl c))
    (H:=lastCluster T y e c eq) ht diff big h

#print axioms three_two125
end Torus.Five.Profile
