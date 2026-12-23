import TorusFiveArborLevelAllPrimes
namespace Torus.Pencil.Arbor
open Finset Torus.Tree Torus.Square
variable {p a d b x y k : ℕ} [Fact p.Prime] {z : ℕ → ℤ} {i r : ZMod p}

namespace Depth
variable {n t u h c e A B D:ℕ} {l j s U V W:ZMod p} {f:ℕ→ZMod p}
local notation "F" => ZMod p

theorem spareChain (H:Feasible p (a+1) n z)
    (chain:∀j<D,Room p a j z):Silent p a D z:=by
  induction D generalizing z with
  | zero=>intro x hx d hd;omega
  | succ D ih=>
    obtain ⟨r,R,W⟩:=chain 0 (Nat.succ_pos D)
    have Q:=spare H.lip (limited H.free) R W
    rintro x hx (_|d) hd u U
    · exact Q x hx u (mem_units.mpr U)
    rw [shift_load H.lip Q d u hx]
    apply ih ((H.raise_height (Nat.le_succ n)).cut Q) _ x hx d (by omega) u U
    intro j hj
    obtain ⟨s,S,K⟩:=chain (j+1) (by omega)
    exact ⟨s,S,fun y hy=>by rw [←shift_load H.lip Q _ _ hy];exact K y hy⟩

/-- Some subgraph after exactly k input digits are fixed has all the
    first D levels silent. -/
inductive Pocket (p D:ℕ) [Fact p.Prime]:ℕ→ℕ→(ℕ→ℤ)→Prop where
  | found {a:ℕ} {z:ℕ→ℤ} : Silent p a D z → Pocket p D 0 a z
  | step {k a:ℕ} {z:ℕ→ℤ} (i:ZMod p) : Pocket p D k a (child z i) →
      Pocket p D (k+1) (a+1) z

theorem Silent.down (L:Silent p (a+1) D z) (lip:Lip p z) (i:F):
    Silent p a D (child z i):=by
  intro x hx d hd r R
  have K:=L _ (put_lt i hx) d hd r R
  rw [load_step lip] at K
  exact (mul_eq_zero.mp (Nat.add_eq_zero_iff.mp K).2).resolve_left (prime p).ne_zero

theorem Silent.pocket (L:Silent p a D z) (lip:Lip p z) (le:k≤a):Pocket p D k a z:=by
  induction k generalizing a z with
  | zero=>exact .found L
  | succ k ih=>
    obtain ⟨a,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (show a≠0 by omega)
    exact .step 0 (ih (L.down lip 0) (lip.sub 0) (by omega))

structure Barren (p D A a n:ℕ) [Fact p.Prime] (z:ℕ→ℤ):Prop where
  good:Feasible p (a+1) n z
  room:A≤a
  empty:¬Pocket p D A a z

theorem Barren.down (E:Barren p D (A+1) (a+1) (n+1) z) (i:F):
    Barren p D A a n (child z i):=by
  exact ⟨E.good.restrict i,Nat.le_of_succ_le_succ E.room,fun L=>E.empty (.step i L)⟩

theorem Barren.reject (E:Barren p D A a n z) (sum:t+1+k=D)
    (P:Prefix p (a+1) t z) (N:r≠0) (zero:∀x<p^(a+1),load (a+1) t r z x=0)
    (chain:∀j<k,Room p a (t+1+j) z):False:=by
  have S:=prefixSilent E.good P N zero
  apply E.empty
  apply Silent.pocket _ E.good.lip E.room
  apply spareChain E.good
  intro j hj
  by_cases L:j<t+1
  · exact ⟨r,N,fun x hx=>by rw [S x hx j L r N];exact Nat.pow_pos (prime p).pos⟩
  rw [show j=t+1+(j-(t+1)) by omega]
  exact chain _ (by omega)

#print axioms Barren.reject

end Depth

end Torus.Pencil.Arbor
