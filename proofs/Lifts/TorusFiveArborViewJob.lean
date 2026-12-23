import TorusFiveArborViewEcho
namespace Torus.Compression.Repair.Prune
open Finset Torus.Tree Torus.Digits Torus.Pencil Torus.Chain Torus.Chain.Divide
open Torus.Pencil.Arbor.Depth Torus.Compression.Pivot Torus.Compression.Pivot.Majority
open Torus.Compression.Pivot.Majority.Rays
open scoped Classical
variable {p a b k h r s d m n D:ℕ} [Fact p.Prime] {A B C:Point}
variable {ι κ:Type} {f:ι→κ→Point} {g:ι→Point} {i j l:ι}
variable {R T U V X Y W:ℤ} {z w:ℕ→ℤ} {e t:ℕ} {σ:ι→κ}

namespace Switch
variable {x y o i₀ j₀ v u:ℕ} {S A₁ B₁:ℤ} {π:ℕ→ℕ}

namespace View

def Blank (p a d:ℕ) (z w:ℕ→ℤ):Prop:=
  ∀x<p^(a+1),∀y<p^(a+1),x≠y → Bundle p a d z x y → ¬w x≡w y [ZMOD (p:ℤ)^(a+1+d)]

omit [Fact p.Prime] in
theorem blank_iff (P:Low p a d z w):
    Short p (a+1) (d+1) w ↔ Apart p a d z ∧ Blank p a d z w:=by
  constructor
  · intro T
    refine ⟨P.apart T,?_⟩
    intro x X y Y I V E
    apply T _ X _ Y _ (Nat.lt_succ_self _) (exact_at X Y I V.1)
    rw [show a+(d+1)=a+1+d by omega]
    exact Int.modEq_iff_dvd.mp E
  rintro ⟨A,B⟩ x X y Y e E G H
  have K:=(P y Y).sub (P x X)
  by_cases L:e<a
  · exact A _ X _ Y _ L G ((K.of_dvd (pow_dvd_pow _ (by omega:e+(d+1)≤a+d))).dvd_iff.mp H)
  have V:e=a:=by omega
  subst e
  rw [show a+(d+1)=a+1+d by omega] at H
  have I:x≠y:=by rintro rfl;exact G.2 (by simp)
  have D:=K.dvd_iff.mp ((pow_dvd_pow _ (by omega:a+d≤a+1+d)).trans H)
  exact B _ X _ Y I ⟨G.1,Int.modEq_iff_dvd.mpr D⟩ (Int.modEq_iff_dvd.mpr H)

structure Job (p a d:ℕ) (z:ℕ→ℤ) (x:ℕ) (w:ℕ→ℤ):Prop where
  low : w x≡z x [ZMOD (p:ℤ)^(a+d)]
  trace : ∀S:ℤ,Active p a d z x S → ∃u,Echo p a d z w x S u
  blank : ∀y<p^(a+1),x≠y → Bundle p a d z x y → ¬w x≡w y [ZMOD (p:ℤ)^(a+1+d)]
  avoid : ∀y<p^(a+1),x≠y → Bundle p a d z x y → ∀S:ℤ,
    Meet p d (a+1+d) w S x y → ¬Outer p a d z x S
  localLine : ∀y<p^(a+1),∀o<p^(a+1),x≠y → x≠o → y≠o →
    Bundle p a d z x y → Bundle p a d z x o → ∀S:ℤ,
    Meet p d (a+1+d) w S x y → ¬Meet p d (a+1+d) w S x o

def Jobs (p a d:ℕ) (z w:ℕ→ℤ):Prop:=∀x<p^(a+1),Job p a d z x w

omit [Fact p.Prime] in
theorem jobs_iff:Jobs p a d z w ↔ Low p a d z w ∧ Trace p a d z w ∧
    Blank p a d z w ∧ Avoid p a d z w ∧ Local p a d w:=by
  constructor
  · intro G
    have P:Low p a d z w:=fun _ X=>(G _ X).low
    refine ⟨P,fun _ X=>(G _ X).trace,fun _ X=>(G _ X).blank,?_,?_⟩
    · intro x X y Y I E S M
      exact (G _ X).avoid _ Y I (pins E (P.base X Y M)) _ M
    intro x X y Y o Z I J K E F S M N
    exact (G _ X).localLine _ Y _ Z I J K (pins E (P.base X Y M))
      (pins F (P.base X Z N)) _ M N
  rintro ⟨P,C,B,V,U⟩ x X
  exact ⟨P _ X,C _ X,B _ X,fun _ Y I E=>V _ X _ Y I E.1,
    fun _ Y _ Z I J K E F=>U _ X _ Y _ Z I J K E.1 F.1⟩

theorem jobs (H:Feasible p (a+1) (a+1+(d+1)) z) (L:Lip p w):
    (Low p a d z w ∧ Trace p a d z w ∧ Feasible p (a+1) (a+1+(d+1)) w ∧
      Short p (a+1) (d+1) w) ↔ Apart p a d z ∧ Jobs p a d z w:=by
  rw [jobs_iff]
  constructor
  · rintro ⟨P,C,F,T⟩
    obtain ⟨A,B⟩:=(blank_iff P).mp T
    obtain ⟨U,V⟩:=(C.criterion P H L).mp F
    exact ⟨A,P,C,B,V,U⟩
  rintro ⟨A,P,C,B,V,U⟩
  exact ⟨P,C,(C.criterion P H L).mpr ⟨U,V⟩,(blank_iff P).mpr ⟨A,B⟩⟩

end View

end Switch

end Torus.Compression.Repair.Prune
