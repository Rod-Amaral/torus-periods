import TorusArc

/-!
# A conic chart based at a prescribed point

A symmetric family of scaled tangent lines on a full arc determines a
quadratic equation. Choose W to be the tangent at O and X to vanish on
a secant Ou. Evaluating symmetry at u and a third point v determines
both coefficients of every tangent in these coordinates. This gives
the chart without assuming a classification of ovals.
-/
namespace Torus

variable {p : ℕ} [Fact p.Prime]

private theorem zero_form {u v w : XY p} {f : XY p → ZMod p}
    (h : det u v w ≠ 0) (hf : Form f) (hu : f u = 0) (hv : f v = 0) (hw : f w = 0) :
    ∀ x, f x = 0 := by
  obtain ⟨a,b,c,hf⟩ := hf
  rw [hf] at hu hv hw
  intro x
  apply mul_left_cancel₀ h
  rw [hf]
  unfold det
  linear_combination (norm := (unfold det; ring)) det x v w * hu + det u x w * hv + det u v x * hw

private theorem comb_form {W X : XY p → ZMod p} (hw : Form W) (hx : Form X)
    (a b c : ZMod p) : Form (fun x => a*W x + b*X x + c) := by
  obtain ⟨r,s,t,hw⟩ := hw
  obtain ⟨u,v,w,hx⟩ := hx
  refine ⟨a*r+b*u, a*s+b*v, a*t+b*w+c, fun x => ?_⟩
  simp only [hw,hx]
  ring

private theorem interpolate {O u v : XY p} {W X : XY p → ZMod p}
    (h : det O u v ≠ 0) (hW : Form W) (hX : Form X)
    (wo : W O = 0) (xo : X O = 0) (wu : W u ≠ 0) (xu : X u = 0) (xv : X v ≠ 0)
    (f : XY p → ZMod p) (hf : Form f) :
    ∃ a b : ZMod p, ∀ x, f x = a*W x + b*X x + f O := by
  let a := (f u-f O)/W u
  let b := (f v-f O-a*W v)/X v
  refine ⟨a,b,?_⟩
  let g (x : XY p) := f x - (a*W x + b*X x + f O)
  have hg : Form g := by
    obtain ⟨r,s,t,h1⟩ := hf
    obtain ⟨r',s',t',h2⟩ := comb_form hW hX a b (f O)
    refine ⟨r-r',s-s',t-t',fun x => ?_⟩
    unfold g
    simp only at h2
    rw [h2 x,h1 x]
    ring
  have go : g O = 0 := by simp [g,wo,xo]
  have gu : g u = 0 := by simp [g,a,xu,div_mul_cancel₀ _ wu]
  have gv : g v = 0 := by
    unfold g b
    rw [div_mul_cancel₀ _ xv]
    ring
  exact fun x => sub_eq_zero.mp (zero_form h hg go gu gv x)

private theorem full_quadric {s : Finset (XY p)} {O u v : XY p}
    (T : Tangents s 1) (hO : O ∈ s) (hu : u ∈ s) (hv : v ∈ s)
    (W X : XY p → ZMod p)
    (w : ∀ x, W x = T.scale O * T.lines O 0 x)
    (wu : W u ≠ 0) (xu : X u = 0) (xv : X v ≠ 0)
    (span : ∀ f, Form f → ∃ a b : ZMod p, ∀ x, f x = a*W x + b*X x + f O) :
    ∃ A B D : ZMod p, ∀ x ∈ s,
      (A*W x + B*X x + 2)*W x + D*(X x)^2 = 0 := by
  let F (x y : XY p) := T.scale x * T.lines x 0 y
  have sym (x) (hx : x ∈ s) (y) (hy : y ∈ s) : F x y = F y x := by
    by_cases h : x = y
    · rw [h]
    simpa [F,Fin.prod_univ_one] using T.sym x hx y hy h
  have forms (x) (hx : x ∈ s) : Form (F x) := by
    obtain ⟨r,t,l,he⟩ := T.form x hx 0
    refine ⟨T.scale x*r,T.scale x*t,T.scale x*l,fun y => ?_⟩
    unfold F
    rw [he]
    ring
  have coord (x : XY p) : ∃ a b : ZMod p, x ∈ s →
      ∀ y, F x y = a*W y + b*X y + W x := by
    by_cases hx : x ∈ s
    · obtain ⟨a,b,hab⟩ := span _ (forms x hx)
      refine ⟨a,b,fun _ y => ?_⟩
      rw [hab, sym x hx O hO, w x]

    · exact ⟨0,0,fun h => (hx h).elim⟩
  choose a b ab using coord
  have rel (x) (hx : x ∈ s) (y) (hy : y ∈ s) :
      (a x-1)*W y + b x*X y = (a y-1)*W x + b y*X x := by
    have hh := sym x hx y hy
    rw [ab x hx y,ab y hy x] at hh
    linear_combination hh
  let A := (a u-1)/W u
  let B := b u/W u
  let C := (a v-1-A*W v)/X v
  let D := (b v-B*W v)/X v
  refine ⟨A,B+C,D,?_⟩
  intro x hx
  have ha : a x - 1 = A*W x + B*X x := by
    have eq := rel x hx u hu
    rw [xu,mul_zero,add_zero] at eq
    unfold A B
    field_simp
    linear_combination eq
  have hb : b x = C*W x + D*X x := by
    have eq := rel x hx v hv
    rw [ha] at eq
    unfold C D
    field_simp
    linear_combination eq
  have hxx : F x x = 0 := by simp [F, T.van x hx 0]
  rw [ab x hx] at hxx
  linear_combination hxx - W x * ha - X x * hb

private theorem first_form : Form (fun x : XY p => x.1) :=
  ⟨1,0,0,fun _ => by simp⟩

private theorem second_form : Form (fun x : XY p => x.2) :=
  ⟨0,1,0,fun _ => by simp⟩

private theorem chart_injective {s : Finset (XY p)} (hs : Arc s)
    {O : XY p} (hO : O ∈ s) (W X : XY p → ZMod p)
    (nz : ∀ x ∈ s, x ≠ O → W x ≠ 0)
    (span : ∀ f, Form f → ∃ a b : ZMod p, ∀ x, f x = a*W x + b*X x + f O)
    (x) (hx : x ∈ s) (xo : x ≠ O) (y) (hy : y ∈ s) (yo : y ≠ O)
    (t : X x / W x = X y / W y) : x = y := by
  by_contra xy
  have wx := nz x hx xo
  have e := (div_eq_div_iff wx (nz y hy yo)).mp t
  have eq (f : XY p → ZMod p) (hf : Form f) :
      W y * (f x - f O) = W x * (f y - f O) := by
    obtain ⟨a,b,c⟩ := span f hf
    rw [c x,c y]
    linear_combination b * e
  have e1 := eq _ first_form
  have e2 := eq _ second_form

  apply hs O hO x hx y hy xo.symm yo.symm xy
  apply mul_left_cancel₀ wx
  unfold det
  linear_combination (x.2-O.2) * e1 - (x.1-O.1) * e2

private theorem chart_last {s : Finset (XY p)} (hc : s.card = p+1)
    {O : XY p} (hO : O ∈ s) (W X Y : XY p → ZMod p)
    (nz : ∀ x ∈ s, x ≠ O → W x ≠ 0)
    (span : ∀ f, Form f → ∃ a b : ZMod p, ∀ x, f x = a*W x + b*X x + f O)
    (spanY : ∀ f, Form f → ∃ a b c : ZMod p, ∀ x, f x = a*W x + b*X x + c*Y x)
    (inj : ∀ x ∈ s, x ≠ O → ∀ y ∈ s, y ≠ O → X x / W x = X y / W y → x = y)
    (quad : ∀ x ∈ s, (X x)^2 = W x * Y x)
    (z) (hz : z ∉ s) : (X z)^2 - W z * Y z ≠ 0 := by
  intro hn
  have hz' := sub_eq_zero.mp hn
  by_cases wz : W z = 0
  · have xz : X z = 0 := by
      rw [wz,zero_mul] at hz'
      exact eq_zero_of_pow_eq_zero hz'
    have eq (f : XY p → ZMod p) (hf : Form f) : f z = f O := by
      obtain ⟨a,b,h⟩ := span f hf
      rw [h z,wz,xz]
      ring
    have ze : z = O := Prod.ext (eq _ first_form) (eq _ second_form)
    exact hz (ze.symm ▸ hO)
  let t (i : ↥(s.erase O)) := X i.val / W i.val
  have tinj : Function.Injective t := by
    intro x y he
    obtain ⟨xo,hx⟩ := Finset.mem_erase.mp x.property
    obtain ⟨yo,hy⟩ := Finset.mem_erase.mp y.property
    exact Subtype.ext (inj x.val hx xo y.val hy yo he)
  have bij : Function.Bijective t := by
    refine (Fintype.bijective_iff_injective_and_card t).mpr ⟨tinj,?_⟩
    rw [Fintype.card_coe, Finset.card_erase_of_mem hO,hc,ZMod.card,Nat.add_sub_cancel]
  obtain ⟨x,xt⟩ := bij.2 (X z / W z)
  obtain ⟨xo,hx⟩ := Finset.mem_erase.mp x.property
  have wx := nz x hx xo
  have xx := (div_eq_div_iff wx wz).mp xt
  have yy : Y x.val * W z = Y z * W x.val := by
    apply mul_left_cancel₀ (mul_ne_zero wx wz)
    calc
      _ = W x.val * Y x.val * (W z)^2 := by ring
      _ = W z * Y z * (W x.val)^2 := by
        rw [← quad _ hx,← hz',← mul_pow,← mul_pow,xx]
      _ = _ := by ring
  have eq (f : XY p → ZMod p) (hf : Form f) : f x.val * W z = f z * W x.val := by
    obtain ⟨a,b,c,h⟩ := spanY f hf
    rw [h x.val,h z]
    linear_combination b * xx + c * yy
  have ww : W z = W x.val := by
    simpa using eq (fun _ => 1) ⟨0,0,1,fun _ => by simp⟩
  have eq' (f : XY p → ZMod p) (hf : Form f) : f x.val = f z := by
    apply mul_right_cancel₀ wx
    exact (ww ▸ eq f hf)
  have xe : x.val = z := Prod.ext (eq' _ first_form) (eq' _ second_form)
  exact hz (xe ▸ hx)

/-- The projective parametrization of an oval, with an arbitrary member
of the oval as the exceptional point. -/
theorem chart_forms {p : ℕ} (hp : p.Prime) (ho : 2 < p)
    {s : Finset (XY p)} (hs : Arc s) (hc : s.card = p+1)
    (T : Tangents s 1) (O : XY p) (hO : O ∈ s) : ∃ C : Chart s, C.O = O ∧ C.W O = 0 ∧ C.X O = 0 ∧
      C.Y O ≠ 0 ∧ Form C.W ∧ Form C.X ∧ Form C.Y := by
  let _ : Fact p.Prime := ⟨hp⟩
  have two : (2 : ZMod p) ≠ 0 := by
    have nd : ¬p ∣ 2 := fun d => Nat.not_le_of_lt ho (Nat.le_of_dvd (by decide) d)
    simpa using mt (ZMod.natCast_eq_zero_iff 2 p).mp nd
  have large : 2 < (s.erase O).card := by
    rw [Finset.card_erase_of_mem hO,hc,Nat.add_sub_cancel]
    exact ho
  obtain ⟨u,v,w,us,vs,ws,uv,uw,vw⟩ := Finset.two_lt_card_iff.mp large
  obtain ⟨uo,hu⟩ := Finset.mem_erase.mp us
  obtain ⟨vo,hv⟩ := Finset.mem_erase.mp vs
  obtain ⟨wo,hw⟩ := Finset.mem_erase.mp ws
  let W (x : XY p) := T.scale O * T.lines O 0 x
  let X (x : XY p) := det O u x
  have fW : Form W := by
    obtain ⟨a,b,c,h⟩ := T.form O hO 0
    refine ⟨T.scale O*a,T.scale O*b,T.scale O*c,fun x => ?_⟩
    unfold W
    rw [h]
    ring
  have fX : Form X := by
    refine ⟨O.2-u.2,u.1-O.1,O.1*u.2-u.1*O.2,fun x => ?_⟩
    unfold X det
    ring
  have nz (x) (hx : x ∈ s) (xo : x ≠ O) : W x ≠ 0 := by
    simpa [W,Fin.prod_univ_one] using T.nz O hO x hx xo.symm
  have xv : X v ≠ 0 := hs O hO u hu v hv uo.symm vo.symm uv
  have xu : X u = 0 := by unfold X det; ring
  have xO : X O = 0 := by simp [X,det]
  have wO : W O = 0 := by simp [W,T.van O hO 0]
  have span := interpolate (O:=O) (u:=u) (v:=v) xv fW fX wO xO (nz _ hu uo) xu xv
  obtain ⟨A,B,D,eq⟩ := full_quadric T hO hu hv W X (fun _ => rfl) (nz _ hu uo) xu xv span
  have dn : D ≠ 0 := by
    intro he
    have van (x) (hx : x ∈ s) (xo : x ≠ O) : A*W x + B*X x + 2 = 0 := by
      have ex := eq x hx
      rw [he,zero_mul,add_zero] at ex
      exact (mul_eq_zero.mp ex).resolve_right (nz _ hx xo)
    have z := zero_form (hs _ hu _ hv _ hw uv uw vw) (comb_form fW fX A B 2)
      (van _ hu uo) (van _ hv vo) (van _ hw wo) O
    simp [wO,xO,two] at z
  let Y (x : XY p) := -(A*W x+B*X x+2)/D
  have quad (x) (hx : x ∈ s) : (X x)^2 = W x * Y x := by
    unfold Y
    field_simp
    linear_combination eq x hx
  have sp (f) (hf : Form f) : ∃ a b c : ZMod p, ∀ x, f x = a*W x + b*X x + c*Y x := by
    obtain ⟨a,b,e⟩ := span _ hf
    refine ⟨a-f O*A/2,b-f O*B/2,-f O*D/2,fun x => ?_⟩
    rw [e x]
    unfold Y
    field_simp
    ring
  have yo : Y O ≠ 0 := by simp [Y,wO,xO,two,dn]
  have fY : Form Y := by
    obtain ⟨a,b,c,h⟩ := comb_form fW fX A B 2
    refine ⟨-a/D,-b/D,-c/D,fun x => ?_⟩
    change ∀ x, A*W x+B*X x+2 = _ at h
    unfold Y
    rw [h]
    ring
  have inj := chart_injective hs hO W X nz span
  refine ⟨⟨O,hO,W,X,Y,fun x => X x / W x,nz,?_,?_,inj,sp,
    chart_last hc hO W X Y nz span sp inj quad⟩,rfl,wO,xO,yo,fW,fX,fY⟩
  · intro x hx xo
    exact (mul_div_cancel₀ _ (nz x hx xo)).symm
  · intro x hx xo
    have hn := nz x hx xo
    field_simp
    linear_combination -(quad _ hx)

theorem chart {p : ℕ} (hp : p.Prime) (ho : 2 < p)
    {s : Finset (XY p)} (hs : Arc s) (hc : s.card = p+1)
    (T : Tangents s 1) (O : XY p) (hO : O ∈ s) : ∃ C : Chart s, C.O = O := by
  obtain ⟨C,h,_⟩ := chart_forms hp ho hs hc T O hO
  exact ⟨C,h⟩

end Torus
