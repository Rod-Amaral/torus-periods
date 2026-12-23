import TorusFiveArborLayersIff
namespace Torus.Projection.Energy.Fill
open Finset Torus.Shear
open scoped Classical
variable {p a d b k r n m : ℕ} {ι κ:Type} {f:ι→Point} {V:Finset ι}
variable {t c x y:ℤ} {P Q:Point} {W:Finset Point}


namespace Rect
variable {q l h i j:ℕ} {A B:Point}

variable {u v w:Play m} {g h₁:Play n} {D E:Play m→Play n→ℤ}


namespace Layers
open Genuine
variable {F G:ι→Point} {x₀ y₀:ι} {R:Root p (p*m)} {Z:Play (p*m)→Play n→ℤ} {X Y:Play (p*m)}

def Always (m k d:ℕ):Prop:=
  ∀(ι:Type) (f:ι→Point) (V:Finset ι),m*k≤V.card+d → Bell.Fits m k f V → Sheets m k f V

theorem fixed (hm:0<m) (A:m.primeFactors.card≤2) (K:2≤k):
    Always m k d ↔ Rect.Thin m d:=by
  rw [←Bell.sharp hm K]
  exact ⟨fun H _ _ _ J B=>close hm A (H _ _ _ J B),
    fun H _ _ _ J B=>(H _ _ _ J B).layers hm A⟩

theorem always_two (hm:0<m):
    Always m 2 d ↔ m.primeFactors.card≤2 ∧ Rect.Thin m d:=by
  refine ⟨fun H=>?_,fun K=>(fixed hm K.1 le_rfl).mpr K.2⟩
  have B:m.primeFactors.card≤2:=by
    have X:Within m 0:=by
      intro p hp a ha r _ _
      right
      have P:=Nat.pow_pos hp.pos (n:=a/2)
      have Q:=Nat.le_self_pow (by omega:a-a/2≠0) p
      have:=hp.two_le
      rw [edge,Torus.Compression.Pivot.Majority.Rays.Fan.Offset.Pool.Full.Threshold.boundary]
      omega
    have S:Sparse m 0:=fun _ _ hp _ _ _ Q _=>False.elim (hp.pos.not_ge Q)
    have A:=Genuine.general hm X S
    apply A.2.2.mp
    intro ι f n hn C V J
    have W:=A.2.1 ι f n hn C V J
    exact (H _ _ _ (by omega) W).pair hm
  exact ⟨B,(fixed hm B le_rfl).mp H⟩

theorem every (hm:0<m):
    (∀k,Always m k d) ↔ m.primeFactors.card≤2 ∧ Rect.Thin m d:=by
  refine ⟨fun H=>(always_two hm).mp (H 2),?_⟩
  rintro ⟨A,B⟩ k ι f V J K
  exact (repair_all hm B J K).layers hm A

theorem at_failure (hp:p.Prime) (hq:q.Prime) (N:p≠q)
    (P:p∣m) (Q:q∣m) (hm:0<m) (A:m.primeFactors.card≤2):
    ∃(ι:Type) (f:ι→Point) (V:Finset ι),V.card+(p+q-2)=m*2 ∧
      Bell.Fits m 2 f V ∧ ¬Pair m f V:=by
  obtain ⟨α,U,F,K,J,T⟩:=Bell.lift_pair hp hq N P Q hm le_rfl
  exact ⟨α,F,U,J,K,fun Y=>T ((iff_pair hm A).mp Y)⟩

end Layers


end Rect

end Torus.Projection.Energy.Fill
