import TorusFiveArborPoolSplit
namespace Torus.Compression
open Finset Torus.Tree Torus.Digits Torus.Pencil Torus.Chain.Divide
open scoped Classical
variable {p a b k h r s d m n D:ℕ} [Fact p.Prime] {A B C:Point}
variable {ι κ:Type} {f:ι→κ→Point} {g:ι→Point} {q:κ→Point} {i j l:ι} {u v w:κ}
variable {c:ι→ℕ} {R T U V X Y:ℤ} {z:ℕ→ℤ}

namespace Pivot
open Torus.Chain Torus.Pencil.Arbor.Depth
variable {W Z:ℤ} {j₀ t:ℕ}

namespace Majority
variable {S T₀:Finset (ZMod (p^k))} {A₁ B₁ C₁:Point} {σ:ι→κ}

namespace Rays
variable {F:ι→Point} {M:Finset ι} {θ:ZMod (p^k)}

namespace Fan
open Torus.Compression.Sums
variable {F₀ G:ι→ℤ} {I J K E:Finset ι} {α β γ δ μ ν ξ:ZMod p} {c₀ t₀:ℤ}

namespace Offset
variable {F₁ F₂ F₃:ι→ZMod p} {N e b₀:ℕ} {u₀ v₀ w₀ l₀:ℤ}

namespace Pool
variable {L:ι→ℤ} {T:Finset ι}

namespace Full
variable {F₁₁:ι→ℤ} {R₁:Finset ι}

namespace Threshold
variable {S:Finset ι} {c:ℕ}

theorem difference (f:ι→ZMod p) (S:Finset ι) (V:∀x,(sliceAt S f x).card≤c)
    (x:ZMod p):
    S.card+c≤p*c+(sliceAt S f x).card:=by
  have K:(∑i:ZMod p,((sliceAt S f i).card+if i=x then c else 0))≤
      ∑i:ZMod p,(c+if i=x then (sliceAt S f x).card else 0):=by
    apply sum_le_sum
    intro i _
    by_cases Q:i=x
    · simp [Q,add_comm]
    simpa [Q] using V i
  simpa only [sum_add_distrib,mass,sum_ite_eq',mem_univ,ite_true,sum_const,card_univ,
    ZMod.card,smul_eq_mul] using K

theorem Cell.bounds (H:Cell p k h L G E J S) (B:h+r=k)
    (M:∀u v:ℕ,u+v=k → c≤p^u+p^v):
    S.card≤p^r ∧ (¬Safe p k S L G → S.card+J.card+c≤p^r+p^k+2):=by
  induction r generalizing h S with
  | zero=>
    rw [add_zero] at B
    subst h
    obtain ⟨A,T⟩:=H.endpoints
    exact ⟨by simpa using A,fun R=>False.elim (R T)⟩
  | succ r ih=>
    by_cases Q:S.Nonempty
    · by_cases T:Same p (h+1) S L
      · obtain ⟨f,K,N⟩:=H.split (by omega) T Q
        have V (x:ZMod p):=(ih (K x) (by omega))
        have F (x:ZMod p):=(V x).1
        have Z:S.card≤p^(r+1):=by
          rw [pow_succ',←mass S f]
          simpa only [sum_const,card_univ,ZMod.card,smul_eq_mul] using
            (sum_le_sum (s:=univ) (fun i _=>F i))
        refine ⟨Z,?_⟩
        intro R
        unfold Safe at R
        push Not at R
        obtain ⟨i,X,j,Y,D,t,U⟩:=R
        have W:¬Safe p k (sliceAt S f (f j)) L G:=fun A=>A i
          (mem_filter.mpr ⟨X,N _ X _ Y t U⟩) j (mem_filter.mpr ⟨Y,rfl⟩) D t U
        have:=difference f S F (f j)
        have:=(V (f j)).2 W
        rw [pow_succ']
        omega
      obtain ⟨A,T,R⟩:=H.mixed (by omega) T
      have:=H.dense
      have V:S.card*p^h≤p^k:=by omega
      have L:S.card≤p^(r+1):=by
        rw [←B,add_comm,pow_add] at V
        exact Nat.le_of_mul_le_mul_right V (pow_pos (Fact.out:p.Prime).pos _)
      refine ⟨L,fun _=>?_⟩
      have K:=M h (r+1) B
      have W:2*S.card+2*p^h≤S.card*p^h+4:=by nlinarith
      omega
    rw [not_nonempty_iff_eq_empty.mp Q]
    simp [Safe]

#print axioms Cell.bounds

end Threshold

end Full

end Pool

end Offset

end Fan

end Rays

end Majority

end Pivot

end Torus.Compression
