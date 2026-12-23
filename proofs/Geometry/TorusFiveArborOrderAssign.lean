import TorusFiveArborOrderBand
namespace Torus.Pencil.Arbor
open Finset Torus.Tree Torus.Square
variable {p a d b x y k : ℕ} [Fact p.Prime] {z : ℕ → ℤ} {i r : ZMod p}

namespace Depth
variable {n t u h c e A B D:ℕ} {l j s U V W:ZMod p} {f:ℕ→ZMod p}
local notation "F" => ZMod p

namespace Orders
variable {q J K M L:ℕ} {w:ℕ→ℤ} {g:ℕ→ℕ}

open Peaks
/-- Order J receives a level g J. In the same block the sum of
    the indices is fixed. Successive blocks move strictly upwards. -/
structure Allocation (p M n:ℕ) [Fact p.Prime] (z:ℕ→ℤ) (g:ℕ→ℕ):Prop where
  bound:∀J<M,g J+M<n
  peak:∀J<M,Peak p M J (g J) z
  blocks:∀J K,J<K → K<M → g J+J=g K+K ∨ g J<g K

theorem Allocation.distinct (R:Allocation p M n z g) (U:J<M) (V:K<M) (ne:J≠K):
    g J≠g K:=by
  rcases ne.lt_or_gt with h|h
  · have:=R.blocks J K h V;omega
  have:=R.blocks K J h U;omega

def join (k t:ℕ) (g:ℕ→ℕ) (J:ℕ):ℕ:=if J<k then t-J else (t+1)+g (J-k)

theorem Allocation.extend (R:Allocation p (a+1) h w g) (I:Within p a (t+1) k z w u)
    (kt:k≤t+1) (N:h+(t+1+k)=n)
    (early:∀J<k,Peak p (k+(a+1)) J (t-J) z):Allocation p (k+(a+1)) n z (join k t g):=by
  have h₀:=R.bound 0 (Nat.succ_pos a)
  constructor
  · intro J H
    unfold join
    split
    · omega
    have:=R.bound (J-k) (by omega)
    omega
  · intro J H
    unfold join
    split
    next U=>exact early _ U
    next U=>
      have B:=(R.peak (J-k) (by omega)).up I
      rwa [show k+(J-k)=J by omega] at B
  intro J K A B
  unfold join
  split
  · split <;>omega
  next ne=>
    rw [ite_eq_right (by omega:¬K<k)]
    have:=R.blocks (J-k) (K-k) (by omega) (by omega)
    omega

theorem assign (odd:2<p) (H:Feasible p (a+1) n z):
    ∃g,Allocation p (a+1) n z g:=by
  induction a using Nat.strong_induction_on generalizing z n with
  | ind a ih=>
    obtain ⟨t,W,P,B⟩:=earliest odd H
    obtain ⟨b,ba,bt,E,R⟩:=used H P B
    rcases ba.eq_or_lt with rfl|e
    · refine ⟨fun J=>t-J,fun _ _=>by omega,fun J h=>R J (by omega),?_⟩
      intro J K A C
      omega
    let l:=a-(b+1)
    have A:a=l+b+1:=by unfold l;omega
    have U:Pocket p (t+1) (b+1) a z:=by
      rw [A] at H P B E ⊢
      exact earlyPocket H P B bt E
    obtain ⟨u,hu,h,w,N,L,D⟩:=U.flatten odd H
    have I:Within p (a-(b+1)) (t+1) (b+1) z w u:=⟨hu,D⟩
    obtain ⟨g,G⟩:=ih (a-(b+1)) (by omega) L
    rw [show a+1=b+1+(a-(b+1)+1) by omega] at R ⊢
    exact ⟨_,G.extend I (by omega) N (fun J h=>R J (by omega))⟩

#print axioms assign
#print axioms Allocation.distinct

end Orders

end Depth

end Torus.Pencil.Arbor
