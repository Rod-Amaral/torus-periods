import TorusFiveArborViewJob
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

def Task (p a d:ℕ) (z:ℕ→ℤ) (x:ℕ) (w:ℕ→ℤ):Prop:=
  ∀i<p^(a+1),Bundle p a d z x i → Job p a d z i w

def Ready (p a d:ℕ) (z:ℕ→ℤ):Prop:=∀x<p^(a+1),∃w,Task p a d z x w

noncomputable def piece (p a d:ℕ) (z:ℕ→ℤ) (x:ℕ):ℕ→ℤ:=
  Classical.epsilon (Task p a d z x)

noncomputable def glue (p a d:ℕ) (z:ℕ→ℤ) (x:ℕ):ℤ:=
  let i:=x%p^(a+1)
  piece p a d z i i

omit [Fact p.Prime] in
theorem self (p a d:ℕ) (z:ℕ→ℤ) (x:ℕ):Bundle p a d z x x:=
  ⟨by simp [Same],Int.ModEq.refl _⟩

omit [Fact p.Prime] in
theorem common (V:Bundle p a d z x y):piece p a d z x=piece p a d z y:=by
  have K:Task p a d z x=Task p a d z y:=by
    funext w
    exact propext ⟨fun T _ Y U=>T _ Y (V.reverse.past U),
      fun T _ X U=>T _ X (V.past U)⟩
  rw [piece,piece,K]

omit [Fact p.Prime] in
theorem glued (Y:y<p^(a+1)) (V:Bundle p a d z x y):
    glue p a d z y=piece p a d z x y:=by
  simp only [glue,Nat.mod_eq_of_lt Y,common V]

omit [Fact p.Prime] in
theorem Job.copy {f:ℕ→ℤ} (T:Job p a d z x w) (X:x<p^(a+1))
    (V:∀y<p^(a+1),Bundle p a d z x y → f y=w y):Job p a d z x f:=by
  have A:=V x X (self _ _ _ _ _)
  constructor
  · rw [A];exact T.low
  · intro S E
    obtain ⟨u,Q⟩:=T.trace S E
    exact ⟨u,by rw [Echo,A];exact Q⟩
  · intro y Y I B
    rw [A,V _ Y B]
    exact T.blank _ Y I B
  · intro y Y I B S M
    rw [Meet,A,V _ Y B] at M
    exact T.avoid _ Y I B _ M
  intro y Y o Z I J K B C S M N
  rw [Meet,A,V _ Y B] at M
  rw [Meet,A,V _ Z C] at N
  exact T.localLine _ Y _ Z I J K B C _ M N

omit [Fact p.Prime] in
theorem Ready.jobs (R:Ready p a d z):Jobs p a d z (glue p a d z):=by
  intro x X
  have K:Task p a d z x (piece p a d z x):=Classical.epsilon_spec (R _ X)
  exact (K _ X (self _ _ _ _ _)).copy X (fun _ Y V=>glued Y V)

theorem Ready.lip (D:0<d) (H:Lip p z) (R:Ready p a d z):Lip p (glue p a d z):=by
  have P:Preserve p (a+1) z (glue p a d z) (fun _=>d-1):=by
    intro i X
    rw [show a+1+(d-1)=a+d by omega]
    exact (R.jobs i X).low
  apply Prune.lip (k:=0) P H (fun i X=>⟨i,X,Nat.ModEq.refl _,rfl⟩)
  intro i
  simp only [glue,Nat.mod_mod]

theorem decompose (D:0<d) (H:Feasible p (a+1) (a+1+(d+1)) z):
    (∃w,Low p a d z w ∧ Trace p a d z w ∧ Feasible p (a+1) (a+1+(d+1)) w ∧
      Short p (a+1) (d+1) w) ↔ Apart p a d z ∧ Ready p a d z:=by
  constructor
  · rintro ⟨w,P,C,F,T⟩
    obtain ⟨A,U⟩:=(jobs H F.lip).mp ⟨P,C,F,T⟩
    exact ⟨A,fun _ _=>⟨w,fun _ X _=>U _ X⟩⟩
  rintro ⟨A,R⟩
  exact ⟨_,(jobs H (R.lip D H.lip)).mpr ⟨A,R.jobs⟩⟩

theorem Ready.possible (D:0<d) (H:Feasible p (a+1) (a+1+(d+1)) z)
    (A:Apart p a d z) (R:Ready p a d z):Possible p a d z:=by
  obtain ⟨w,P,_,F,T⟩:=(decompose D H).mpr ⟨A,R⟩
  exact ⟨w,P,F,T⟩

end View

end Switch

end Torus.Compression.Repair.Prune
