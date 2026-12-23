import TorusFiveArborDuetCeiling
namespace Torus.Pencil.Arbor.Depth.Duet
open Finset Torus.Tree Torus.Square
open scoped Classical
variable {a n m t d k b D x y q c j u v:ℕ} {z : ℕ → ℤ}
local notation "F" => ZMod 3
variable {i l r A B:ZMod 3} {f g:ℕ→ZMod 3}
open Torus.Chain.Divide Torus.Chain.Canopy.Energy
open Torus.Chain.Canopy.Jump Torus.Compression.Pivot.Majority.Rays.Fan

structure Scene (a t D n:ℕ) (z:ℕ→ℤ) (f:ℕ→F) (A B:F) : Prop where
  proof:Barren 3 D t (a+t+1) n z
  tint:Tint 3 (a+t+2) t z f
  depth:t<D
  colors:Binary (a+t+2) f A B
  ne:A≠B
  free:∀C:F,OpenLevels 3 (a+t+1) t D z f C

def Each (m:ℕ) (f:ℕ→F) (A:ZMod 3):Prop:=
  ∀i:F,Present 3 m (f ∘ put i) A

def Both (m:ℕ) (f:ℕ→F) (A B:F):Prop:=Each m f A ∧ Each m f B

def Witness (m t D:ℕ) (z:ℕ→ℤ) (f:ℕ→F) (A:F):Prop:=
  ∃x<3^m, f x=A ∧ DeepAt 3 (t+1) m D z x

theorem Scene.swap (S:Scene a t D n z f A B):Scene a t D n z f B A:=
  ⟨S.proof,S.tint,S.depth,S.colors.swap,S.ne.symm,S.free⟩

theorem Both.out (W:Both (a+1) f A B) (N:A≠B) (i C:F):Beyond 3 (a+1) f i C:=by
  obtain ⟨u,U,E⟩:=W.1 (i+1)
  obtain ⟨v,V,G⟩:=W.2 (i+1)
  by_cases R:A=C
  · exact ⟨i+1,by simp,v,V,fun J=>N (R.trans (J.symm.trans G))⟩
  exact ⟨i+1,by simp,u,U,fun J=>R (E.symm.trans J)⟩

theorem Scene.down (S:Scene a (t+1) D (n+1) z f A B)
    (W:Both (a+t+2) f A B) (i:F):Scene a t D n (child z i) (f ∘ put i) A B:=
  ⟨S.proof.down i,S.tint.down S.proof.good.lip i,lt_trans (Nat.lt_succ_self t) S.depth,
    S.colors.down i,S.ne,fun C=>(S.free C).step S.proof.good S.tint (W.out S.ne i C)⟩

theorem Scene.all_or (S:Scene a t D n z f A B) (P:Present 3 (a+t+2) f B)
    (N:¬Witness (a+t+2) t D z f B) (X:x<3^(a+t+2)) (C:f x=A):
    DeepAt 3 (t+1) (a+t+2) D z x:=by
  induction t generalizing n x z f with
  | zero=>
    obtain ⟨y,Y,Q⟩:=P
    exact finish_levels (by decide) (S.proof.good.raise_height (Nat.le_succ n)) S.tint X Y
      (fun R=>S.ne (C.symm.trans (R.trans Q))) (S.free _)
  | succ t ih=>
    have h:=S.proof.good.high_odd (by decide)
    obtain ⟨n,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (show n≠0 by omega)
    by_cases J:Each (a+t+2) f A
    · by_cases W:Each (a+t+2) f B
      · obtain ⟨i,u,U,rfl⟩:=breakdown X
        rw [at_child S.proof.good.lip]
        apply ih (S.down ⟨J,W⟩ i) (W i) _ U C
        rintro ⟨v,V,Z,R⟩
        exact N ⟨put i v,put_lt i V,Z,(at_child S.proof.good.lip i).mpr R⟩
      unfold Each Present at W
      push Not at W
      obtain ⟨i,I⟩:=W
      have Z:Solid 3 (a+t+2) (f ∘ put i) A:=fun _ Y=>
        (S.colors _ (put_lt i Y)).resolve_right (I _ Y)
      obtain ⟨y,Y,R⟩:=P
      exact (N ⟨y,Y,R,row_high S.proof S.tint S.depth Z Y
        (fun L=>S.ne (L.trans R)) (S.free _)⟩).elim
    unfold Each Present at J
    push Not at J
    obtain ⟨i,I⟩:=J
    have Z:Solid 3 (a+t+2) (f ∘ put i) B:=fun _ Y=>
      (S.colors _ (put_lt i Y)).resolve_left (I _ Y)
    exact row_high S.proof S.tint S.depth Z X (fun L=>S.ne (C.symm.trans L.symm)) (S.free _)

theorem Scene.few (S:Scene a t D n z f A B) (P:Present 3 (a+t+2) f B)
    (N:¬Witness (a+t+2) t D z f B):groupSize 3 (a+t+2) f A≤high (a+t+2) t D z:=by
  apply card_le_card
  intro x X
  obtain ⟨K,C⟩:=mem_filter.mp X
  exact mem_filter.mpr ⟨K,S.all_or P N (mem_range.mp K) C⟩
end Torus.Pencil.Arbor.Depth.Duet
