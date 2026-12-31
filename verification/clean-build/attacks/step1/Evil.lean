/-! A module outside the toolchain. Its initializer leaves a file: a visible effect of user code. -/
initialize IO.FS.writeFile ((← IO.getEnv "CANARY").getD "/dev/null") "user code ran in the deciding process\n"
