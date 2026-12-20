import TorusFiveAgree

/-! No common prefix of 25 entries can have five rows of type 2,2,1. -/
namespace Torus.Five.Profile.Band
open Torus.Pencil Balanced Finset
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
variable {T : Data} {n : ℕ} (G : Band T n)

theorem occur (i k : K) (u v : ℤ) (e : (u:K) = k) (p : G.Z i k ≡ v [ZMOD 25]) :
    Occurs T (n+1) G.a 1 G.t (rep i+5*u) v := by
  refine ⟨G.idx i k,?_,?_⟩
  · rw [G.loc]
    obtain ⟨q,hq⟩ := five_dvd (u-rep k) (by rw [Int.cast_sub,e,cast_rep,sub_self])
    exact Int.modEq_iff_dvd.mpr ⟨q,by omega⟩
  rw [G.code,one_mul,show 3+(n+1)=n+2+2 by omega,pow_add _ (n+2) 2]
  exact (Int.ModEq.mul_left' p).add_left _

theorem no_small (ht : Valid T) (small : ∀ i, Small (G.val i)) : False := by
  choose f w using fun i => encode (small i) (G.clean ht i)
  choose x u nu pos using fun i => (w i).positions (G.clean ht i)
  let k := fun (i : K) (h e : ℤ) => x i+(e:K)*arm h*u i
  let F : Form := {
    X := fun i => rep (x i)
    R := fun i => rep (u i)
    Y := fun i h => G.Z i (k i h 1)
    unit := fun i => by rw [cast_rep];exact nu i
  }
  apply F.impossible ht (d:=n+1) (a:=G.a) (t:=G.t) (b:=1) (f:=f)
    (by have := G.le;omega) (by decide)
  intro i h hh
  have E : G.val i (k i h 1) = center (f i) + h*radius (f i) := pos i h 1 hh (Or.inl rfl)
  refine ⟨E,?_⟩
  intro r hr
  apply G.occur i (k i h r)
  · simp [k,F]
  exact G.agree ht w (E.trans (pos i h r hh hr).symm)

theorem alternative (ht : Valid T) :
    ∃ i, 4 ≤ (univ.image (G.val i)).card ∨ ∃ z, 3 ≤ (fiber (G.val i) z).card := by
  by_contra! h
  exact G.no_small ht (fun i => ⟨Nat.le_of_lt_succ (h i).1,fun z => Nat.le_of_lt_succ ((h i).2 z)⟩)

#print axioms no_small
#print axioms alternative
end Torus.Five.Profile.Band
