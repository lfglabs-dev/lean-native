import ArmLower.Programs
import ArmLower.Search

/-!
# Instances

The bytes of the example programs, as `compile` makes them. The kernel runs `compile`; each theorem is
then the general one.
-/

namespace ArmLower

open Arm64 AsmCore Feas Programs LeanNative.Loop.Mach
open LeanNative.Loop hiding St

/-- The bytes of a list of instruction words. -/
def ofWords (ws : List (BitVec 32)) : List (BitVec 8) := ws.flatMap bytesOf

def sumCode : List (BitVec 8) :=
  ofWords [
    0xd343fc23, 0xd2800001, 0xd2800002, 0x14000005, 0xd37df044, 0xf8646804, 0x8b040021, 0x91000442,
    0xeb03005f, 0x54ffff63, 0xaa0103e0, 0xd65f03c0]

def trialCode : List (BitVec 8) :=
  ofWords [
    0xd2800001, 0xd2800022, 0x14000007, 0x9ac20810, 0x9b028203, 0xf100007f, 0x54000041, 0x8b020021,
    0x91000442, 0xeb00005f, 0x54ffff23, 0x8b000020, 0xd65f03c0]

def divisorCode : List (BitVec 8) :=
  ofWords [
    0xcb0003e1, 0x8a010001, 0x9ac10809, 0xd2800000, 0xd2800003, 0xf2b00003, 0xd2800002, 0x14000007,
    0x8b030005, 0x9b057ca4, 0xeb09009f, 0x9a8090a0, 0xd341fc63, 0x91000442, 0xf100805f, 0x54ffff23,
    0x91000400, 0xd341fc0d, 0xd280006c, 0xd280004b, 0xd280002a, 0xd29fffe8, 0xf2bfffe8, 0xd2800000,
    0xd2800002, 0x14000022, 0x8b020043, 0x91000463, 0x9b0c7c64, 0xca0b0085, 0x9b057c64, 0xcb040144,
    0x91000486, 0x9b067ca5, 0x9b047c84, 0x91000486, 0x9b067ca5, 0x9b047c84, 0x91000486, 0x9b067ca5,
    0x9b047c84, 0x91000484, 0x9b047ca4, 0x9b047d24, 0xd360fc85, 0x8a080067, 0x9b077ca5, 0x8a080086,
    0x9b077cc6, 0xd360fcc6, 0x8b0600a5, 0xd360fca5, 0xeb03009f, 0x9a8403e4, 0x8b040063, 0xf10000bf,
    0x9a9f0063, 0x8b030000, 0x91000442, 0xeb0d005f, 0x54fffbc3, 0x8b010021, 0xd1000421, 0x9b017c00,
    0xd65f03c0]

def gcdCode : List (BitVec 8) :=
  ofWords [
    0x14000005, 0x9ac10810, 0x9b018202, 0xaa0103e0, 0xaa0203e1, 0xf100003f, 0x54ffff61, 0xd65f03c0]

def scaleCode : List (BitVec 8) :=
  ofWords [
    0xd3401c45, 0x92800071, 0x8a110022, 0x928000f1, 0x8a110044, 0xd2800006, 0x14000003, 0xf826687f,
    0x910020c6, 0xeb0400df, 0x54ffffa3, 0x14000003, 0x3824687f, 0x91000484, 0xeb02009f, 0x54ffffa3,
    0xd342fc27, 0xd2800066, 0xd2800001, 0x14000009, 0xd37ef422, 0xb8626804, 0x9b067c84, 0xd3407c84,
    0x8b050084, 0xd3407c84, 0xb8226864, 0x91000421, 0xeb07003f, 0x54fffee3, 0xaa0303e0, 0xd65f03c0]

def filterCode : List (BitVec 8) :=
  ofWords [
    0xd343fc28, 0xd37df101, 0xd2800110, 0x8b080e04, 0x928000f1, 0x8a110085, 0xd2800006, 0x14000003,
    0xf826687f, 0x910020c6, 0xeb0500df, 0x54ffffa3, 0x14000003, 0x3825687f, 0x910004a5, 0xeb0400bf,
    0x54ffffa3, 0xd2800004, 0xd2800005, 0x14000009, 0xd37df0a6, 0xf8666807, 0xeb07005f, 0x54000082,
    0xd37df086, 0xf8266867, 0x91000484, 0x910004a5, 0xeb0800bf, 0x54fffee3, 0xf8216864, 0xaa0303e0,
    0xd65f03c0]

def popCode : List (BitVec 8) :=
  ofWords [
    0xd343fc23, 0xd2800001, 0xd2800002, 0x14000009, 0xd37df044, 0xf8646804, 0x9e670080, 0x0e205800,
    0x0e31b800, 0x9e660004, 0x8b040021, 0x91000442, 0xeb03005f, 0x54fffee3, 0xaa0103e0, 0xd65f03c0]

def compact32Code : List (BitVec 8) :=
  ofWords [
    0xd3407c44, 0xd342fc25, 0xd37ef4a2, 0xd2800110, 0x8b050a05, 0x928000f1, 0x8a1100a6, 0xd2800007,
    0x14000003, 0xf827687f, 0x910020e7, 0xeb0600ff, 0x54ffffa3, 0x14000003, 0x3826687f, 0x910004c6,
    0xeb0500df, 0x54ffffa3, 0x928001f1, 0x8a110021, 0x4e040c98, 0x4e040ff0, 0xd2800030, 0x4e040e17,
    0xd2800050, 0x4e040e11, 0xd2800087, 0xd2800005, 0xd2800006, 0x14000038, 0x3ce66814, 0x6eb83692,
    0x4e321e00, 0x4e721ee1, 0x4ea11c12, 0x6e126213, 0x6e136215, 0x4eb58673, 0x6e134215, 0x4eb58673,
    0x4eb28675, 0x0e1c3ea8, 0x6eb08e52, 0x4e321e80, 0x4e721e01, 0x4ea11c16, 0x4e321e60, 0x4e721e01,
    0x4ea11c13, 0x4e371e72, 0x6eb08e54, 0x4e341ec0, 0x4e741e01, 0x4ea11c15, 0x6eb08e52, 0x6e205a52,
    0x4e321ec0, 0x4e721e01, 0x4ea11c16, 0x6e1022d6, 0x4eb61eb5, 0x4e341e60, 0x4e741e01, 0x4ea11c14,
    0x4e321e60, 0x4e721e01, 0x4ea11c12, 0x6e102252, 0x4eb21e92, 0x4e311e53, 0x6eb08e72, 0x4e321ea0,
    0x4e721e01, 0x4ea11c12, 0x6eb08e73, 0x6e205a73, 0x4e331ea0, 0x4e731e01, 0x4ea11c13, 0x6e104273,
    0x4eb31e52, 0x3ca56872, 0xcb0800e8, 0x8b0808a5, 0x910040c6, 0xeb0100df, 0x54fff903, 0x14000007,
    0xb8616806, 0xeb06009f, 0x54000062, 0xb8256866, 0x910010a5, 0x91001021, 0xeb02003f, 0x54ffff23,
    0xd342fca0, 0xf8226860, 0xaa0303e0, 0xd65f03c0]

def compact64Code : List (BitVec 8) :=
  ofWords [
    0xd343fc25, 0xd37df0a4, 0xd2800110, 0x8b050e05, 0x928000f1, 0x8a1100a6, 0xd2800007, 0x14000003,
    0xf827687f, 0x910020e7, 0xeb0600ff, 0x54ffffa3, 0x14000003, 0x3826687f, 0x910004c6, 0xeb0500df,
    0x54ffffa3, 0x928001f1, 0x8a110021, 0x4e080c56, 0x4e080ff0, 0xd2800030, 0x4e080e11, 0xd2800047,
    0xd2800005, 0xd2800006, 0x14000020, 0x3ce66813, 0x6ef63672, 0x4e321e00, 0x4e721e21, 0x4ea11c14,
    0x6e144212, 0x4ef48655, 0x4e183ea8, 0x6ef08e94, 0x4e341e60, 0x4e741e01, 0x4ea11c13, 0x4e341e40,
    0x4e741e01, 0x4ea11c12, 0x4e311e54, 0x6ef08e92, 0x4e321e60, 0x4e721e01, 0x4ea11c12, 0x6ef08e94,
    0x6e205a94, 0x4e341e60, 0x4e741e01, 0x4ea11c13, 0x6e104273, 0x4eb31e52, 0x3ca56872, 0xcb0800e8,
    0x8b080ca5, 0x910040c6, 0xeb0100df, 0x54fffc03, 0x14000007, 0xf8616806, 0xeb06005f, 0x54000062,
    0xf8256866, 0x910020a5, 0x91002021, 0xeb04003f, 0x54ffff23, 0xd343fca0, 0xf8246860, 0xaa0303e0,
    0xd65f03c0]

theorem sum_code : compile sumK = some sumCode := by decide +kernel
theorem trial_code : compile trialK = some trialCode := by decide +kernel
theorem divisor_code : compile divisorK = some divisorCode := by decide +kernel
theorem gcd_code : compile gcdK = some gcdCode := by decide +kernel
theorem scale_code : compile scaleK = some scaleCode := by decide +kernel
theorem filter_code : compile filterK = some filterCode := by decide +kernel
theorem pop_code : compile popK = some popCode := by decide +kernel
theorem compact32_code : compile compact32K = some compact32Code := by decide +kernel
theorem compact64_code : compile compact64K = some compact64Code := by decide +kernel

variable {xs : List Arg} {prog : CpuProgram} {s : St}

theorem sum_correct (hb : sumK.inBounds xs = true) (hs : Before sumK xs sumCode s) :
    StepReaches prog (After sumK xs s) s := compile_correct sum_code hb prog hs

theorem trial_correct (hb : trialK.inBounds xs = true) (hs : Before trialK xs trialCode s) :
    StepReaches prog (After trialK xs s) s := compile_correct trial_code hb prog hs

theorem divisor_correct (hb : divisorK.inBounds xs = true) (hs : Before divisorK xs divisorCode s) :
    StepReaches prog (After divisorK xs s) s := compile_correct divisor_code hb prog hs

theorem gcd_correct (hb : gcdK.inBounds xs = true) (hs : Before gcdK xs gcdCode s) :
    StepReaches prog (After gcdK xs s) s := compile_correct gcd_code hb prog hs

theorem scale_correct (hb : scaleK.inBounds xs = true) (hs : Before scaleK xs scaleCode s) :
    StepReaches prog (After scaleK xs s) s := compile_correct scale_code hb prog hs

theorem filter_correct (hb : filterK.inBounds xs = true) (hs : Before filterK xs filterCode s) :
    StepReaches prog (After filterK xs s) s := compile_correct filter_code hb prog hs

theorem pop_correct (hb : popK.inBounds xs = true) (hs : Before popK xs popCode s) :
    StepReaches prog (After popK xs s) s := compile_correct pop_code hb prog hs

theorem compact32_correct (hb : compact32K.inBounds xs = true) (hs : Before compact32K xs compact32Code s) :
    StepReaches prog (After compact32K xs s) s := compile_correct compact32_code hb prog hs

theorem compact64_correct (hb : compact64K.inBounds xs = true) (hs : Before compact64K xs compact64Code s) :
    StepReaches prog (After compact64K xs s) s := compile_correct compact64_code hb prog hs

end ArmLower
